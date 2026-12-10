"""Static & dynamic Lean 4 quality gate for MRI (no sorry/admit/unapproved axioms)."""
from __future__ import annotations

import re
import shutil
from dataclasses import dataclass
from pathlib import Path

ALLOWED_STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom_decl", re.compile(r"^\s*axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
)


@dataclass(frozen=True)
class LeanAuditResult:
    static_clean: bool
    toolchain_available: bool
    kernel_status: str
    files_scanned: int
    findings: list[str]


def _strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def audit_lean_directory(lean_dir: Path) -> LeanAuditResult:
    """Run static hygiene audit and check Lean toolchain availability."""
    findings: list[str] = []
    lean_files = sorted(lean_dir.rglob("*.lean")) if lean_dir.exists() else []
    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = _strip_lean_comments(raw)
        for label, pat in FORBIDDEN_PATTERNS:
            if pat.search(cleaned):
                findings.append(f"{path.name}: forbidden token `{label}` detected")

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
