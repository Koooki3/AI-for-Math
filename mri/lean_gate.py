"""Static & dynamic Lean 4 quality gate for MRI (no sorry/admit/unapproved axioms + Palomar)."""
from __future__ import annotations

import json
import re
import shutil
from dataclasses import dataclass
from pathlib import Path

ALLOWED_STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

PALOMAR_MAX_LINES = 10_000
PALOMAR_CHALLENGE_MAX_LINES = 1_000
PALOMAR_CHALLENGE_MAX_BYTES = 100 * 1024

FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom_decl", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("debug.skipKernelTC", re.compile(r"\bdebug\s*\.\s*skipKernelTC\b")),
    ("sorryAsAxiom", re.compile(r"\bsorryAsAxiom\b")),
)


@dataclass(frozen=True)
class LeanAuditResult:
    static_clean: bool
    toolchain_available: bool
    kernel_status: str
    files_scanned: int
    findings: list[str]

    @property
    def compliant(self) -> bool:
        return self.static_clean


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'?!"


def _strip_lean_comments(text: str) -> str:
    """Scan Lean 4 source, stripping nested block comments, line comments, and string interiors.

    Correctly handles:
    - Arbitrarily nested Lean 4 block comments `/- ... /- ... -/ ... -/` (preserving newlines)
    - Line comments `-- ...` (preserving trailing newline)
    - String literals `"..."` with `\\` escapes (masked to `""` so `"sorry"` never false-positives)
    - Character literals `'a'`, `'\\"'`, `'\\\\'` (so `'\\"'` never opens a string literal)
    """
    out: list[str] = []
    n = len(text)
    i = 0
    comment_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        if comment_depth > 0:
            if ch == "/" and i + 1 < n and text[i + 1] == "-":
                comment_depth += 1
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "/":
                comment_depth -= 1
                if comment_depth == 0:
                    out.append(" ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif in_string:
            if ch == "\\":
                if i + 1 < n and text[i + 1] == "\n":
                    out.append("\n")
                i += 2 if i + 1 < n else 1
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and i + 1 < n and text[i + 1] == "-":
                comment_depth = 1
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "-":
                nl = text.find("\n", i + 2)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            elif ch == '"':
                in_string = True
                out.append('"')
                i += 1
            elif ch == "'" and (i == 0 or not _is_ident_char(text[i - 1])):
                if i + 3 < n and text[i + 1] == "\\" and text[i + 2] != "\n" and text[i + 3] == "'":
                    out.append("''")
                    i += 4
                elif i + 2 < n and text[i + 1] not in ("'", "\\", "\n") and text[i + 2] == "'":
                    out.append("''")
                    i += 3
                else:
                    out.append(ch)
                    i += 1
            else:
                out.append(ch)
                i += 1

    return "".join(out)


def _check_palomar_file(path: Path, raw: str, byte_size: int, findings: list[str]) -> None:
    lines = raw.removeprefix("\ufeff").splitlines()
    first_line = _strip_lean_comments(lines[0]).strip() if lines else ""
    if first_line != "module":
        findings.append(f"{path.name}: Palomar requires `module` on line 1")
    if len(lines) > PALOMAR_MAX_LINES:
        findings.append(f"{path.name}: exceeds {PALOMAR_MAX_LINES} lines ({len(lines)} lines)")
    if path.name.endswith("Challenge.lean"):
        if len(lines) > PALOMAR_CHALLENGE_MAX_LINES:
            findings.append(
                f"{path.name}: Challenge file exceeds {PALOMAR_CHALLENGE_MAX_LINES} lines ({len(lines)} lines)"
            )
        if byte_size > PALOMAR_CHALLENGE_MAX_BYTES:
            findings.append(f"{path.name}: Challenge file exceeds 100 KiB ({byte_size} bytes)")


def _check_comparator_json(comp_path: Path, findings: list[str]) -> None:
    try:
        data = json.loads(comp_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        findings.append(f"{comp_path.name}: invalid JSON ({exc})")
        return

    if not isinstance(data, dict):
        findings.append(f"{comp_path.name}: expected JSON object")
        return

    if data.get("enable_nanoda") is not True:
        findings.append(f"{comp_path.name}: enable_nanoda must be true")

    axiom_key = next(
        (k for k in ("permitted_axioms", "allowed_axioms", "axioms", "standard_axioms") if k in data),
        None,
    )
    if axiom_key is None:
        findings.append(f"{comp_path.name}: missing permitted_axioms")
        return

    axioms = data[axiom_key]
    if not isinstance(axioms, list) or any(not isinstance(a, str) for a in axioms):
        findings.append(f"{comp_path.name}: {axiom_key} must be a list of strings")
        return

    disallowed = sorted(set(axioms) - ALLOWED_STANDARD_AXIOMS)
    if disallowed:
        findings.append(f"{comp_path.name}: disallowed axioms {disallowed}")


def audit_lean_directory(lean_dir: Path, check_palomar: bool = False) -> LeanAuditResult:
    """Run static hygiene audit, optional Palomar compliance checks, and toolchain probe."""
    lean_dir = Path(lean_dir)
    findings: list[str] = []
    lean_files = (
        sorted(p for p in lean_dir.rglob("*.lean") if ".lake" not in p.relative_to(lean_dir).parts)
        if lean_dir.exists()
        else []
    )
    for path in lean_files:
        raw_bytes = path.read_bytes()
        raw = raw_bytes.decode("utf-8")
        cleaned = _strip_lean_comments(raw)
        is_challenge = path.name.endswith("Challenge.lean")
        for label, pat in FORBIDDEN_PATTERNS:
            if label == "sorry" and is_challenge:
                continue
            if pat.search(cleaned):
                findings.append(f"{path.name}: forbidden token `{label}` detected")
        if check_palomar:
            _check_palomar_file(path, raw, len(raw_bytes), findings)

    if check_palomar:
        comp_path = lean_dir / "comparator.json"
        if comp_path.is_file():
            comp_files = [comp_path]
        elif lean_dir.exists():
            comp_files = sorted(
                p for p in lean_dir.rglob("comparator*.json") if ".lake" not in p.relative_to(lean_dir).parts
            )
        else:
            comp_files = []
        if not comp_files:
            findings.append("comparator.json: missing required Palomar configuration")
        else:
            for cf in comp_files:
                _check_comparator_json(cf, findings)

    lake_path = shutil.which("lake")
    toolchain_ok = lake_path is not None
    kernel_status = "NOT_RUN_PENDING_LAKE_BUILD" if toolchain_ok else "BLOCKED_LEAN4_NOT_INSTALLED"
    return LeanAuditResult(
        static_clean=(len(findings) == 0),
        toolchain_available=toolchain_ok,
        kernel_status=kernel_status,
        files_scanned=len(lean_files),
        findings=findings,
    )


def audit_palomar_compliance(lean_dir: Path) -> LeanAuditResult:
    """Run full Lean 4 static hygiene and Palomar submission compliance audit."""
    return audit_lean_directory(lean_dir, check_palomar=True)
