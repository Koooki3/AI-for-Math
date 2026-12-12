# AI for Math (MRI)

Autonomous, formally verified mathematical research workspace (`EI` + `RI v0.5.5` + `Autoresearch`).

- **Core Verification & Governance**: `mri/certificates.py`, `mri/lean_gate.py`, `mri/governance.py`, `mri/autoresearch_loop.py`, `mri/project_lint.py`
- **Active Project**: `projects/degree-sensitivity/` (`52/52` 3-kernel Lean 4 `M4` theorems; `paper-A/`, `paper-B/`)
- **Verify Locally**:
  ```powershell
  C:\anaconda\envs\kooki\python.exe -m pytest -q
  C:\anaconda\envs\kooki\python.exe -m mri.project_lint "d:\AI for Math"
  ```
- **Audit & Ablation Artifacts**: `outputs/document-inventory.json`, `outputs/mri-ablation-report.md`, `outputs/mri-hardening-and-invariants.md`
