"""Adversarial audit of Terwilliger SDP on (18,6), (19,6), (20,6), (21,6) and exact conditioning check."""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SRC = Path(__file__).resolve().parents[1] / "src"
EXP = Path(__file__).resolve().parent
for p in (str(ROOT), str(SRC), str(EXP)):
    if p not in sys.path:
        sys.path.insert(0, p)

from run_tier0_full_terwilliger import solve_full_terwilliger_sdp  # noqa: E402


def main() -> None:
    for n, d in ((10, 4), (15, 5), (18, 6), (19, 6), (20, 6), (21, 6)):
        r = solve_full_terwilliger_sdp(n, d, max_iters=30, tighten_p_rounds=2)
        print(
            f"(n={n:2d}, d={d}): feasible={str(r['feasible']):5s} "
            f"cuts={r.get('cuts', 0):4d} reason={r['reason']}",
            flush=True,
        )


if __name__ == "__main__":
    main()
