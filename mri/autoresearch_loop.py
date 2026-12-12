"""Adapted Autoresearch fixed-budget experiment logger & contract enforcer for MRI."""
from __future__ import annotations

import json
import math
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

TSV_HEADER = "commit\tmetric_value\tmemory_gb\tstatus\tdescription\n"
VALID_STATUSES = frozenset({"keep", "discard", "crash", "proved"})
VALID_TRUST_TIERS = frozenset(
    {
        "E0_UNVERIFIED",
        "E1_LOGGED",
        "E2_ENV_REPRODUCIBLE",
        "E3_RI_SCORE_REPLAY_VERIFIED",
        "M0_HEURISTIC",
        "M1_SOLVER_REPORTED",
        "M2_EXACT_CERTIFIED",
        "M3_COMPLETE_PROOF",
        "M4_KERNEL_VERIFIED",
        "L0_NUMERIC_HEURISTIC",
        "L1_EXACT_ARITHMETIC_CERTIFIED",
        "L2_RI_SCORE_REPLAY_VERIFIED",
        "L3_LEAN4_KERNEL_VERIFIED",
    }
)


def _require_finite_number(val: Any, name: str, *, nonneg: bool = False) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise TypeError(f"{name} must be a finite int/float, got {type(val).__name__}")
    out = float(val)
    if not math.isfinite(out):
        raise ValueError(f"{name} must be finite, got {val!r}")
    if nonneg and out < 0.0:
        raise ValueError(f"{name} must be non-negative, got {out}")
    return out


def _require_clean_token(val: str, name: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{name} must be a non-empty string")
    if any(ch in val for ch in ("\t", "\n", "\r")):
        raise ValueError(f"{name} must not contain tab/CR/LF characters")
    return val.strip()


@dataclass
class AutoresearchRunRecord:
    commit: str
    metric_value: float
    memory_gb: float
    status: str
    description: str
    timestamp_utc: float
    wall_seconds: float
    verifier_sha256: str
    trust_tier: str
    metadata: dict[str, Any]


class AutoresearchLedger:
    """Append-only 5-column results.tsv + structured JSONL companion log with integrity check."""

    def __init__(self, work_dir: Path) -> None:
        self.work_dir = Path(work_dir)
        self.work_dir.mkdir(parents=True, exist_ok=True)
        self.tsv_path = self.work_dir / "results.tsv"
        self.jsonl_path = self.work_dir / "runs.jsonl"
        if not self.tsv_path.exists():
            self.tsv_path.write_text(TSV_HEADER, encoding="utf-8", newline="\n")

    def append(
        self,
        *,
        commit: str,
        metric_value: float,
        memory_gb: float,
        status: str,
        description: str,
        wall_seconds: float,
        verifier_sha256: str,
        trust_tier: str,
        metadata: dict[str, Any] | None = None,
    ) -> AutoresearchRunRecord:
        if status not in VALID_STATUSES:
            raise ValueError(f"Invalid status {status!r}; expected one of {sorted(VALID_STATUSES)}")
        if trust_tier not in VALID_TRUST_TIERS:
            raise ValueError(f"Invalid trust_tier {trust_tier!r}; expected a valid MRI tier")
        clean_commit = _require_clean_token(commit, "commit")
        clean_sha = _require_clean_token(verifier_sha256, "verifier_sha256")
        mv = _require_finite_number(metric_value, "metric_value")
        mg = _require_finite_number(memory_gb, "memory_gb", nonneg=True)
        ws = _require_finite_number(wall_seconds, "wall_seconds", nonneg=True)
        clean_desc = description.replace("\t", " ").replace("\r", " ").replace("\n", " ").strip()
        meta = metadata or {}
        # Fail closed on NaN/Inf in metadata before appending to either log!
        rec = AutoresearchRunRecord(
            commit=clean_commit,
            metric_value=mv,
            memory_gb=mg,
            status=status,
            description=clean_desc,
            timestamp_utc=time.time(),
            wall_seconds=ws,
            verifier_sha256=clean_sha,
            trust_tier=trust_tier,
            metadata=meta,
        )
        json_line = json.dumps(asdict(rec), sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        tsv_line = f"{rec.commit}\t{rec.metric_value:.6f}\t{rec.memory_gb:.3f}\t{rec.status}\t{rec.description}\n"
        with self.tsv_path.open("a", encoding="utf-8", newline="\n") as f:
            f.write(tsv_line)
        with self.jsonl_path.open("a", encoding="utf-8", newline="\n") as f:
            f.write(json_line)
        return rec

    def verify_integrity(self) -> tuple[bool, list[str]]:
        """Verify TSV <-> JSONL parity, header integrity, and strict finite JSON rows."""
        errors: list[str] = []
        if not self.tsv_path.is_file():
            return False, ["missing results.tsv"]
        tsv_lines = self.tsv_path.read_text(encoding="utf-8").splitlines()
        if not tsv_lines or (tsv_lines[0] + "\n") != TSV_HEADER:
            errors.append("results.tsv header mismatch")
        tsv_rows = tsv_lines[1:]
        jsonl_rows = (
            [ln for ln in self.jsonl_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
            if self.jsonl_path.is_file()
            else []
        )
        if len(tsv_rows) != len(jsonl_rows):
            errors.append(f"row count mismatch: tsv={len(tsv_rows)} != jsonl={len(jsonl_rows)}")
            return False, errors
        for idx, (tline, jline) in enumerate(zip(tsv_rows, jsonl_rows, strict=True)):
            cols = tline.split("\t")
            if len(cols) != 5:
                errors.append(f"row {idx}: expected 5 TSV columns, got {len(cols)}")
                continue
            try:
                jobj = json.loads(jline)
            except json.JSONDecodeError as exc:
                errors.append(f"row {idx}: invalid JSONL ({exc})")
                continue
            if cols[0] != jobj.get("commit") or cols[3] != jobj.get("status"):
                errors.append(f"row {idx}: TSV/JSONL commit or status mismatch")
            if jobj.get("trust_tier") not in VALID_TRUST_TIERS:
                errors.append(f"row {idx}: invalid trust_tier {jobj.get('trust_tier')!r}")
        return (len(errors) == 0), errors
