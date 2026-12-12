# AI for Math (MRI)

Autonomous, formally verified mathematical research workspace (`EI` + `RI v0.5.5` + `Autoresearch`).

- **Core Verification & Governance**: `mri/certificates.py`, `mri/lean_gate.py`, `mri/governance.py`, `mri/autoresearch_loop.py`, `mri/project_lint.py`, `mri/sync_ri.py`
- **Active Project**: `projects/degree-sensitivity/` (`52/52` 3-kernel Lean 4 `M4` theorems; `paper-A/`, `paper-B/`)
- **Verify Locally** (run inside the `kooki` Python environment):
  ```sh
  python -m pytest --basetemp work/.pytest_tmp -q
  python -m mri.project_lint .
  python -m mri.sync_ri --check
  ```
- **Sync Pinned RI Runtime**:
  ```sh
  python -m mri.sync_ri --source <path-to-Research-Infrastructure> --update-pin
  ```
- **Audit & Ablation Artifacts**: `outputs/document-inventory.json`, `outputs/mri-ablation-report.md`, `outputs/mri-hardening-and-invariants.md`
