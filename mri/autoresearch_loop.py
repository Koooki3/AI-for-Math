"""Adapted Autoresearch fixed-budget experiment logger & contract enforcer for MRI."""
from __future__ import annotations

import json
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

TSV_HEADER = "commit\tmetric_value\tmemory_gb\tstatus\tdescription\n"
VALID_STATUSES = frozenset({"keep", "discard", "crash", "proved"})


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
    """Append-only 5-column results.tsv + structured JSONL companion log."""

    def __init__(self, work_dir: Path) -> None:
        self.work_dir = work_dir
        self.work_dir.mkdir(parents=True, exist_ok=True)
        self.tsv_path = self.work_dir / "results.tsv"
        self.jsonl_path = self.work_dir / "runs.jsonl"
        if not self.tsv_path.exists():
            self.tsv_path.write_text(TSV_HEADER, encoding="utf-8")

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
        clean_desc = description.replace("\t", " ").replace("\n", " ").strip()
        rec = AutoresearchRunRecord(
            commit=commit,
            metric_value=float(metric_value),
            memory_gb=float(memory_gb),
            status=status,
            description=clean_desc,
            timestamp_utc=time.time(),
            wall_seconds=float(wall_seconds),
            verifier_sha256=verifier_sha256,
            trust_tier=trust_tier,
            metadata=metadata or {},
        )
        with self.tsv_path.open("a", encoding="utf-8") as f:
            f.write(f"{rec.commit}\t{rec.metric_value:.6f}\t{rec.memory_gb:.3f}\t{rec.status}\t{rec.description}\n")
        with self.jsonl_path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(asdict(rec), sort_keys=True, ensure_ascii=True) + "\n")
        return rec
