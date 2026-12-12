"""Deterministic RI runtime deployment sync & SHA-256 parity checker for AI for Math."""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path
from typing import Any

from mri.governance import PINNED_RI_COMMIT, PINNED_RI_VERSION


def _parse_ri_version(init_path: Path) -> str:
    tree = ast.parse(init_path.read_text(encoding="utf-8"))
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "__version__" for t in node.targets):
            if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                return node.value.value
    raise ValueError(f"Unable to locate __version__ in {init_path}")


def _sha256_tree(ri_pkg_dir: Path) -> dict[str, str]:
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(ri_pkg_dir.glob("*.py"))}


def _read_pin_strict(path: Path) -> tuple[str | None, str | None]:
    if not path.is_file():
        return None, f"missing pin file: {path.name}"
    raw = path.read_bytes()
    if raw.startswith((b"\xef\xbb\xbf", b"\xff\xfe", b"\xfe\xff")) or b"\x00" in raw:
        return None, f"BOM or NUL detected in {path}"
    val = raw.decode("utf-8").strip()
    if not re.fullmatch(r"[0-9a-f]{40}", val):
        return None, f"invalid 40-char commit SHA in {path}: {val!r}"
    return val, None


def verify_ri_deployment(
    repo_root: Path,
    *,
    source_repo: Path | None = None,
    expected_commit: str = PINNED_RI_COMMIT,
    expected_version: str = PINNED_RI_VERSION,
) -> dict[str, Any]:
    """Verify `.ri/runtime` pin consistency, version match, and optional source SHA-256 parity."""
    repo_root = repo_root.resolve()
    ri_dir = repo_root / ".ri"
    runtime_dir = ri_dir / "runtime"
    findings: list[str] = []

    if not runtime_dir.is_dir():
        return {"ok": False, "runtime_present": False, "findings": ["ri: missing .ri/runtime directory"]}

    for pin_path in (ri_dir / "PINNED_COMMIT.txt", runtime_dir / "PINNED_COMMIT.txt"):
        val, err = _read_pin_strict(pin_path)
        if err:
            findings.append(f"ri: {err}")
        elif val != expected_commit:
            findings.append(f"ri: {pin_path.relative_to(repo_root).as_posix()}={val[:8]} != pinned {expected_commit[:8]}")

    init_file = runtime_dir / "ri" / "__init__.py"
    detected_version: str | None = None
    if not init_file.is_file():
        findings.append("ri: missing .ri/runtime/ri/__init__.py")
    else:
        detected_version = _parse_ri_version(init_file)
        if detected_version != expected_version:
            findings.append(f"ri: deployed version {detected_version!r} != pinned {expected_version!r}")

    files_checked = 0
    if source_repo is not None:
        src = source_repo.resolve()
        src_hashes = _sha256_tree(src / "ri")
        dst_hashes = _sha256_tree(runtime_dir / "ri")
        files_checked = len(src_hashes)
        if src_hashes != dst_hashes:
            diff_keys = sorted(k for k in set(src_hashes) | set(dst_hashes) if src_hashes.get(k) != dst_hashes.get(k))
            findings.append(f"ri: SHA-256 mismatch vs source for {diff_keys}")
        for extra in ("pyproject.toml",):
            sp, dp = src / extra, runtime_dir / extra
            if not sp.is_file() or not dp.is_file() or hashlib.sha256(sp.read_bytes()).hexdigest() != hashlib.sha256(dp.read_bytes()).hexdigest():
                findings.append(f"ri: SHA-256 mismatch vs source for {extra}")

    return {
        "ok": len(findings) == 0,
        "runtime_present": True,
        "expected_commit": expected_commit,
        "detected_version": detected_version,
        "source_files_checked": files_checked,
        "findings": findings,
    }


def sync_ri_runtime(repo_root: Path, source_repo: Path, *, update_pin: bool = False) -> dict[str, Any]:
    """Sync `ri/` + `pyproject.toml` from a clean RI checkout into `.ri/runtime` and verify SHA-256 parity."""
    repo_root = repo_root.resolve()
    src = source_repo.resolve()
    dirty = subprocess.check_output(["git", "status", "--porcelain"], cwd=str(src), text=True, timeout=10).strip()
    if dirty:
        raise RuntimeError(f"Refusing to sync from dirty RI checkout: {src}")
    head_sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=str(src), text=True, timeout=10).strip()
    src_version = _parse_ri_version(src / "ri" / "__init__.py")

    ri_dir = repo_root / ".ri"
    runtime_dir = ri_dir / "runtime"
    runtime_dir.mkdir(parents=True, exist_ok=True)
    dst_pkg = runtime_dir / "ri"
    if dst_pkg.exists():
        shutil.rmtree(dst_pkg)
    shutil.copytree(src / "ri", dst_pkg, ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
    shutil.copyfile(src / "pyproject.toml", runtime_dir / "pyproject.toml")
    pin_bytes = f"{head_sha}\n".encode("utf-8")
    (ri_dir / "PINNED_COMMIT.txt").write_bytes(pin_bytes)
    (runtime_dir / "PINNED_COMMIT.txt").write_bytes(pin_bytes)

    if update_pin:
        gov_path = repo_root / "mri" / "governance.py"
        txt = gov_path.read_text(encoding="utf-8")
        txt = re.sub(r'PINNED_RI_VERSION\s*=\s*"[^"]+"', f'PINNED_RI_VERSION = "{src_version}"', txt, count=1)
        txt = re.sub(r'PINNED_RI_COMMIT\s*=\s*"[0-9a-f]{40}"', f'PINNED_RI_COMMIT = "{head_sha}"', txt, count=1)
        gov_path.write_text(txt, encoding="utf-8")

    return verify_ri_deployment(
        repo_root, source_repo=src, expected_commit=head_sha, expected_version=src_version
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--source", type=Path, default=None, help="Path to local Research-Infrastructure checkout")
    parser.add_argument("--check", action="store_true", help="Verify deployment without writing")
    parser.add_argument("--update-pin", action="store_true", help="Also update PINNED_RI_COMMIT/VERSION in mri/governance.py")
    args = parser.parse_args()
    if args.check:
        res = verify_ri_deployment(args.repo, source_repo=args.source)
    else:
        if args.source is None:
            raise SystemExit("--source <ri_repo> is required unless --check is set")
        res = sync_ri_runtime(args.repo, args.source, update_pin=args.update_pin)
    print(json.dumps(res, indent=2))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
