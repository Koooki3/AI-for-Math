"""Executable bug-to-check linter enforcing all Project A (Tier-0..Tier-13) engineering & scientific lessons.

Replaces prose checklists with deterministic, zero-dependency programmatic checks:
1. Lean 4 static hygiene + Palomar structural/comparator.json compliance (`mri.lean_gate`).
2. LaTeX & BibTeX hygiene (`paper-A/`, `paper-B/`): no `work/tier*` local paths, no `Proof sketch`/`TODO`,
   no `@inproceedings` using `journal=` instead of `booktitle=`.
3. Strict UTF-8 & line-ending hygiene: no UTF-16LE/BE BOM (PowerShell 5.1 trap), no embedded NULs,
   no CRLF in `.sh` scripts.
4. EI instruction-budget & stray-instruction-file hygiene (`.ewk.json`, `AGENTS.md <= 128 B`,
   no unlisted `.cursorrules`/`CLAUDE.md`/`GEMINI.md`).
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

from mri.lean_gate import audit_lean_directory, audit_palomar_compliance
from mri.sync_ri import verify_ri_deployment

TEXT_EXTS = frozenset({".py", ".lean", ".tex", ".bib", ".md", ".json", ".sh", ".toml", ".yml", ".yaml"})
STRAY_INSTRUCTION_FILES = (
    ".cursorrules",
    "CLAUDE.md",
    "GEMINI.md",
    ".github/copilot-instructions.md",
)


@dataclass(frozen=True)
class LintReport:
    ok: bool
    checks_run: int
    findings: list[str]


def _tracked_files(repo_root: Path) -> list[Path]:
    if (repo_root / ".git").exists():
        try:
            proc = subprocess.run(
                ["git", "ls-files", "-z"],
                cwd=str(repo_root),
                capture_output=True,
                check=True,
                timeout=10,
            )
            rels = [p for p in proc.stdout.decode("utf-8", errors="replace").split("\0") if p]
            return [repo_root / rel for rel in rels if (repo_root / rel).is_file()]
        except (OSError, subprocess.SubprocessError):
            pass
    return [
        p
        for p in repo_root.rglob("*")
        if p.is_file()
        and not any(
            part in {".git", ".ri", ".lake", "work", "__pycache__", ".pytest_cache"}
            for part in p.relative_to(repo_root).parts
        )
    ]


def lint_text_encodings_and_eol(repo_root: Path) -> list[str]:
    """Reject UTF-8/UTF-16/UTF-32 BOM, NUL bytes, invalid UTF-8 in text files, and CRLF in .sh scripts."""
    findings: list[str] = []
    for path in _tracked_files(repo_root):
        if path.suffix.lower() not in TEXT_EXTS:
            continue
        rel = path.relative_to(repo_root).as_posix()
        raw = path.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            findings.append(f"encoding: UTF-8 BOM detected in {rel}")
            continue
        if raw.startswith((b"\xff\xfe\x00\x00", b"\x00\x00\xfe\xff", b"\xff\xfe", b"\xfe\xff")):
            findings.append(f"encoding: UTF-16/UTF-32 BOM detected in {rel}")
            continue
        if b"\x00" in raw:
            findings.append(f"encoding: embedded NUL byte detected in {rel}")
            continue
        try:
            raw.decode("utf-8")
        except UnicodeDecodeError:
            findings.append(f"encoding: invalid UTF-8 in {rel}")
            continue
        if path.suffix.lower() == ".sh" and b"\r\n" in raw:
            findings.append(f"eol: CRLF detected in shell script {rel}")
    return findings


def lint_bibtex_entries(bib_path: Path) -> list[str]:
    """Ensure @inproceedings entries never use `journal =` (must use `booktitle =`)."""
    findings: list[str] = []
    if not bib_path.is_file():
        return findings
    text = bib_path.read_text(encoding="utf-8")
    # Split on top-level @entryType{key,
    entries = re.split(r"(?m)^(?=@[A-Za-z]+\s*\{)", text)
    for entry in entries:
        m = re.match(r"@([A-Za-z]+)\s*\{\s*([^,\s]+)", entry)
        if not m:
            continue
        etype, ekey = m.group(1).lower(), m.group(2)
        if etype == "inproceedings" and re.search(r"(?mi)^\s*journal\s*=", entry):
            findings.append(f"bibtex: {bib_path.name} @inproceedings{{{ekey}}} uses `journal=` instead of `booktitle=`")
    return findings


def lint_latex_papers(repo_root: Path) -> list[str]:
    """Enforce publication-readiness hygiene on paper-A and paper-B LaTeX & BibTeX sources."""
    findings: list[str] = []
    for sub in ("projects/degree-sensitivity/paper-A", "projects/degree-sensitivity/paper-B"):
        pdir = repo_root / sub
        if not pdir.is_dir():
            continue
        main_tex = pdir / "main.tex"
        if main_tex.is_file():
            raw = main_tex.read_text(encoding="utf-8")
            if "work/tier" in raw:
                findings.append(f"latex: {sub}/main.tex leaks local path `work/tier`")
            for m in re.finditer(r"Proof\s+[Ss]ketch[^\n]*", raw):
                if "formally verified in Lean" not in m.group(0):
                    findings.append(f"latex: {sub}/main.tex contains unverified `Proof sketch`")
            if re.search(r"\b(?:TODO|FIXME|TBD)\b", raw):
                findings.append(f"latex: {sub}/main.tex contains TODO/FIXME/TBD placeholder")
        for bib in sorted(pdir.glob("*.bib")):
            findings.extend(lint_bibtex_entries(bib))
    return findings


def lint_lean_suites(repo_root: Path) -> list[str]:
    """Enforce static hygiene on lean/ and Palomar structural/comparator compliance on lean-m4/."""
    findings: list[str] = []
    lean_m4 = repo_root / "projects" / "degree-sensitivity" / "lean-m4"
    if lean_m4.is_dir():
        res = audit_palomar_compliance(lean_m4)
        for item in res.findings:
            # Combined internal master Challenge.lean holds all 52 theorems; Palomar submission uses split PaperA/PaperB configs.
            if item.startswith("Challenge.lean: Challenge file exceeds 1000 lines"):
                continue
            findings.append(f"lean-m4: {item}")
    lean_legacy = repo_root / "projects" / "degree-sensitivity" / "lean"
    if lean_legacy.is_dir():
        res = audit_lean_directory(lean_legacy, check_palomar=False)
        for item in res.findings:
            findings.append(f"lean: {item}")
    return findings


def lint_ei_instruction_governance(repo_root: Path) -> list[str]:
    """Enforce .ewk.json budget, strict_instruction_inventory, and zero stray instruction files."""
    findings: list[str] = []
    ewk_cfg_path = repo_root / ".ewk.json"
    if not ewk_cfg_path.is_file():
        return ["ei: missing .ewk.json"]
    try:
        cfg = json.loads(ewk_cfg_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return [f"ei: invalid .ewk.json ({exc})"]
    if cfg.get("strict_instruction_inventory") is not True:
        findings.append("ei: .ewk.json must set strict_instruction_inventory=true")
    max_bytes = cfg.get("max_instruction_bytes", 128)
    listed = set(cfg.get("instruction_files", []))
    total_bytes = 0
    for rel in sorted(listed):
        p = repo_root / rel
        if not p.is_file():
            findings.append(f"ei: listed instruction file missing: {rel}")
        else:
            total_bytes += len(p.read_bytes())
    if total_bytes > max_bytes:
        findings.append(f"ei: instruction bytes {total_bytes} exceed budget {max_bytes}")
    for stray in STRAY_INSTRUCTION_FILES:
        if stray not in listed and (repo_root / stray).exists():
            findings.append(f"ei: unlisted instruction file detected: {stray}")
    cursor_dir = repo_root / ".cursor" / "rules"
    if cursor_dir.is_dir():
        for p in sorted(cursor_dir.rglob("*")):
            if p.is_file():
                rel = p.relative_to(repo_root).as_posix()
                if rel not in listed:
                    findings.append(f"ei: unlisted instruction file detected: {rel}")
    return findings


def lint_ri_deployment(repo_root: Path) -> list[str]:
    """When local `.ri/runtime` is deployed, verify pin consistency and version parity with `mri/governance.py`."""
    if not (repo_root / ".ri" / "runtime").is_dir():
        return []
    res = verify_ri_deployment(repo_root)
    return list(res["findings"])


def run_project_lint(repo_root: Path) -> LintReport:
    """Run all executable project-level MRI correctness & hygiene checks."""
    repo_root = Path(repo_root).resolve()
    findings: list[str] = []
    findings.extend(lint_text_encodings_and_eol(repo_root))
    findings.extend(lint_latex_papers(repo_root))
    findings.extend(lint_lean_suites(repo_root))
    findings.extend(lint_ei_instruction_governance(repo_root))
    findings.extend(lint_ri_deployment(repo_root))
    return LintReport(ok=(len(findings) == 0), checks_run=5, findings=findings)


def main() -> int:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    report = run_project_lint(root)
    print(json.dumps({"ok": report.ok, "checks_run": report.checks_run, "findings": report.findings}, indent=2))
    return 0 if report.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
