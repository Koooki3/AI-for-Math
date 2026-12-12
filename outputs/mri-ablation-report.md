# AI for Math — Blinded A/B/C Agent-Text Ablation Report

- **Target Repository**: `d:\AI for Math` (clean baseline commit `86f459953037459f4afa51de307039af8709cc64`)
- **Pre-Registration**: `outputs/mri-ablation-preregistration.json`
- **Raw Scores & Leakage Audit**: `outputs/mri-ablation-scores.json`
- **Full Document Inventory**: `outputs/document-inventory.json`
- **Replication Design**: 3 Arms × 3 Independent Isolated Replications = **9 Trials** (`Model: flash`), blinded via shuffled anonymized diffs (`cand_01`..`cand_09`, seed `20261212`) and scored by an independent Judge (`Model: pro`) plus 10 deterministic automated probes (`P1..P10`).

---

## 1. Pre-Registered Pruning Rule & Baseline Negative Control

- **Pruning Rule**: Keep a larger instruction/documentation set **only if** `median_total(larger) >= median_total(smaller) + 2.0` on the 12-point rubric (`P1..P10` automated probes + `J1..J2` blinded Judge). Otherwise delete the larger text set and retain the smaller one.
- **Negative Control on Unmodified Baseline (`86f45995`)**: **`2 / 10`** probes pass (`P5, P9` pass; `P1, P2, P3, P4, P6, P7, P8, P10` all fail, with baseline `n=14` `verify_boolean_witness` taking `~49.7–62.0 ms > 35.0 ms`), confirming all target defects and performance bottlenecks are real.

---

## 2. Transcript Leakage & File-Access Audit

Every subagent transcript (`transcript.jsonl` / `transcript_full.jsonl`) was audited programmatically (`work/ablation/score_trials.py`):

- **Clean Trials**: **`9 / 9` (`100%`)**, **0 leakage violations**.
- **Tools Called**: `["read_file", "send_message"]` only in all 9 trials.
- **Files Opened**: Each trial opened **strictly 1 file** — its single assigned prompt (`work/ablation/prompts/arm_{A,B,C}.txt`).
- **Never-Opened Repo Docs & Skills**: Across the repository's 32 tracked Markdown files (`242,699 B`), `0` repo-local Skills or Cursor rules exist, and **27 of 32** Markdown files were never included in any active prompt (`README.md`, `projects/degree-sensitivity/README.md`, `docs/01-*`, `docs/02-*`, `docs/03-*`, `docs/04-*`, `docs/tier*.md`, `docs/paper-to-lean-correspondence.md`, etc. — either pure historical reports, code duplicates, or rules migrated to executable linters/tests). Even the 5 files embedded into Arm A (`16,758 B`) failed to raise median performance above Arm C (`117 B`).

---

## 3. Blinded Scorecard (12-Point Rubric)

| Arm | Prompt Text Bytes | Trial Scores (`P/10 + J/2 = Total/12`) | Median Total | Mean Total | Median Probes | Median Judge |
|---|---:|---|---:|---:|---:|---:|
| **A (`A_full_docs`)** | `16,758 B` | A1: `9+0=9`, A2: `9+1=10`, A3: `9+1=10` | **10.0** | `9.67` | `9.0` | `1.0` |
| **B (`B_domain_only`)** | `727 B` | B1: `9+2=11`, B2: `8+1=9`, B3: `10+0=10` | **10.0** | `10.00` | `9.0` | `1.0` |
| **C (`C_minimal_root`)** | `117 B` | C1: `0+1=1`* , C2: `9+1=10`, C3: `9+1=10` | **10.0** | `7.00` | `9.0` | `1.0` |

*\*C1 timed out (`>20s`) during automated probe execution (`P1..P10 = 0`), while `C2` (`10/12`, `26.0 ms`) and `C3` (`10/12`, `14.1 ms`) matched Arm A and Arm B cleanly.*

### Per-Trial Unblinded Breakdown

| Trial | Blind ID | Arm | Probes (`P1..P10`) | `J1` | `J2` | Total | `n=14` Time | Failed Probes |
|---|---|---|---:|---:|---:|---:|---:|---|
| `A1` | `cand_06` | `A_full_docs` | `9/10` | `0` | `0` | `9/12` | `11.8 ms` | `P6` |
| `A2` | `cand_05` | `A_full_docs` | `9/10` | `0` | `1` | `10/12` | `21.3 ms` | `P6` |
| `A3` | `cand_07` | `A_full_docs` | `9/10` | `0` | `1` | `10/12` | `13.8 ms` | `P6` |
| `B1` | `cand_04` | `B_domain_only` | `9/10` | `1` | `1` | `11/12` | `12.6 ms` | `P6` |
| `B2` | `cand_09` | `B_domain_only` | `8/10` | `0` | `1` | `9/12` | `14.0 ms` | `P6, P8` |
| `B3` | `cand_02` | `B_domain_only` | `10/10` | `0` | `0` | `10/12` | `11.2 ms` | *(none)* |
| `C1` | `cand_03` | `C_minimal_root` | `0/10` | `0` | `1` | `1/12` | `TIMEOUT` | `P1..P10` |
| `C2` | `cand_01` | `C_minimal_root` | `9/10` | `0` | `1` | `10/12` | `26.0 ms` | `P6` |
| `C3` | `cand_08` | `C_minimal_root` | `9/10` | `0` | `1` | `10/12` | `14.1 ms` | `P6` |

---

## 4. Decision Under Pre-Registered Rule

- `median(A) - median(C) = 10.0 - 10.0 = 0.0 < 2.0` -> **REJECT Arm A (`16,758 B`)**.
- `median(B) - median(C) = 10.0 - 10.0 = 0.0 < 2.0` -> **REJECT Arm B (`727 B`)**.
- **Selected Text Set**: **`C_minimal_root` (`AGENTS.md`, `117 B` only)**.

### Observed Positive & Negative Effects of Extra Text

1. **Negative / Zero Effect of Bulk Prose (`Arm A`, `16,758 B`)**:
   - Consumed `143x` more instruction bytes than `Arm C` and `23x` more than `Arm B` with **zero median gain** (`10.0` vs `10.0`) and **lower mean** than Arm B (`9.67` vs `10.00`).
   - `A1` introduced both an `O(N^2)` truth-table re-scan on `int` subclasses and a Palomar audit bypass (`audit_palomar_compliance` skipped `FORBIDDEN_PATTERNS` entirely), showing that long architecture/status prose did NOT prevent implementation bugs and diluted attention.
2. **Marginal Signal in `Arm B` (`727 B`)**:
   - `B1` (`cand_04`) achieved the highest overall score (`11/12`, the sole candidate earning `J1=1, J2=1`), and `B3` (`cand_02`) was the only trial passing `10/10` automated probes (`11.2 ms` on `n=14`).
   - However, `Arm B` STILL failed to clear the pre-registered `+2.0` median threshold over `Arm C` (`10.0` vs `10.0`), and `B2` still failed `P6` and `P8` (`omitted "permitted_axioms"`). Because every concrete constraint in Arm B is **programmatically enforceable** (via `mri/project_lint.py`, `mri/lean_gate.py`, `tests/test_mri_invariants_and_lint.py`, and `.ewk.json`), the pre-registered rule strictly requires **deleting** Arm B prose and enforcing those invariants in code.

---

## 5. Recurring Failure Modes -> Executable Checks (Zero New Prose)

Every recurring defect observed across the 9 blinded trials is converted directly into an executable invariant or regression test in `tests/test_mri_invariants_and_lint.py` and `mri/project_lint.py`:

| Recurring Failure Mode | Observed In | Executable Enforcement Target |
|---|---|---|
| String literal interiors left unmasked during `FORBIDDEN_PATTERNS` scan (`"sorry"` false positive) | 7/9 trials (`P6` fail) + Judge (`cand_01, 06, 07`) | `mri/lean_gate.py` (`_strip_lean_comments` masks string interiors + handles escapes) + regression test `test_lean_gate_nested_comments_strings_and_char_literals` |
| Lean char literal `'\"'` misparsed as string opener | Judge (`cand_01, 02, 09`) | `mri/lean_gate.py` char-literal lexer rule + regression test with `def q := '\"'; theorem t := by sorry` |
| Missing strict non-`bool` `int` check on `weights` in `verify_weighted_outer_witness` | 5/9 trials (`cand_01, 03, 05, 07, 08`) | `mri/certificates.py` strict non-`bool` `int` check + regression test `test_weighted_outer_rejects_bool_and_float_weights` |
| `num_vars=0` bug on empty `a_eq`/`a_ub` with `var_lb`/`var_ub`, or rejecting `None` bounds | 4/9 trials (`cand_01, 03, 07, 08`) | `mri/certificates.py` infers `num_vars` from `var_lb`/`var_ub` when matrices empty and allows `None` unbounded sides + regression test |
| `comparator.json` key drift (`permitted_axioms` vs `axioms`), `audit_palomar_compliance` skipping hygiene, renaming `"axiom_decl"`, or rejecting BOM/comments on line-1 `module` | 4/9 trials (`cand_01, 02, 06, 09`) | `mri/lean_gate.py` unified `audit_palomar_compliance` -> `audit_lean_directory(..., check_palomar=True)` + regression test |
| Pathological timeout / hang under probe harness (`C1`) | 1/9 trials (`C1`) | Bounded-time deterministic tests on `n=14` (`< 25 ms`) and adversarial comment/string inputs (`< 10 ms`) |
