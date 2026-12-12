# AI for Math — Hardening, Formal Invariants, Performance & Footprint Report

- **Target Repository**: `d:\AI for Math` (upgraded from baseline `86f45995`)
- **Upstream RI Upgraded**: `d:\桌面\Research Infrastructure` `v0.5.4 -> v0.5.5.dev0` (local commit `c307de98`, `84 passed, 14 subtests passed`, `32/32` mutants `KILLED`, `ewk guard: OK`) synced into `.ri/runtime`
- **Global EI Upgraded & Deployed**: `D:\codex\projects\Engineering-Infrastructure` (local commit `9f19b9c`, `106 + 26` tests OK, `sync-reference --check: OK`, deployed tx `55a86542...`, `integrity: OK` across `antigravity`, `claude`, `codex`, `opencode`)
- **Blinded Ablation Report**: `outputs/mri-ablation-report.md` & `outputs/mri-ablation-scores.json`

---

## 1. Measurable Performance Optimization

Exact zero-floating-point verification (`mri/certificates.py`) benchmarked on `n = 14` (`2^14 = 16,384` Boolean truth-table entries, pure Python stdlib arbitrary-precision integers, zero floats):

| Operation (`n = 14`) | Baseline (`86f45995`) | Hardened & Optimized | Speedup |
|---|---:|---:|---:|
| `mobius_transform_int` | `17.0 ms` | **`4.17 ms`** | **4.08×** |
| `inverse_mobius_int` | `14.3 ms` | **`4.07 ms`** | **3.51×** |
| `verify_boolean_witness` (full round-trip + degree + exact max sensitivity + SHA-256 + Kushilevitz bracket) | `49.7–62.0 ms` | **`10.49 ms`** | **4.7×–5.9×** |

Key mechanisms:
- Replaced triple-nested Python loops in Möbius / inverse-Möbius transforms with 3-bit unrolled + hybrid stride/block C-level `map(operator.sub/add, ...)` passes over exact Python `int`.
- Replaced `O(n · 2^n)` scalar sensitivity loops with bit-plane parallel arbitrary-precision integer arithmetic (`_max_sensitivity_bitpacked`) that works for arbitrary `n >= 0` with zero floating-point error.

---

## 2. Repository & Workspace Footprint Reduction (Zero Regressions)

| Scope | Before | After | Reduction | Mechanism |
|---|---:|---:|---:|---|
| Total `d:\AI for Math` workspace | `493.00 MiB` | **`65.25 MiB`** | **-86.8%** (`-427.75 MiB`) | Removed `242.40 MB` superseded `tier9-d8`/`tier10-d8` `.pbp.gz` proofs (replaced by `D8UnifiedClosure.lean` `M4`) + losslessly compressed `851` raw `.opb` files (`212.91 MB -> 0.31 MB`, **687×**) into verified `opb_instances.tar.xz` archives |
| `projects/degree-sensitivity/work/` | `484.15 MiB` | **`50.23 MiB`** | **-89.6%** (`-433.92 MiB`) | All `.vpb.log`, `.json`, `.txt`, `.sh` evidence kept uncompressed in place; all 84 pytest checks pass |
| Tracked agent-facing prose docs (pruned) | `242,699 B` (32 files) | Pruned 4 redundant docs + compacted 2 READMEs (`-27.9 KiB`) | **-11.5%** tracked prose; active agent root `AGENTS.md` = **`117 B`** (`<= 128 B`) | Enforced blinded ablation winner `C_minimal_root` (`117 B`), deleted `docs/01-*`, `docs/03-*`, `docs/04-*`, `projects/degree-sensitivity/docs/04-*`; compacted root & project READMEs |

---

## 3. Implicit Invariants Discovered, Counterexamples & Formal/Executable Proofs

| ID | Module / System | Implicit Invariant | Counterexample Found on Baseline | Formal Proof / Executable Verification |
|---|---|---|---|---|
| **M-I1a** | `mri/certificates.py` | `canonical_json_bytes` must be strictly RFC-8259 finite (no `NaN`/`Inf` values or float dict keys) | Baseline lacked `allow_nan=False`, silently hashing `{"x": NaN}` | Fixed (`allow_nan=False` + recursive key check); verified in `test_mi1_canonical_json_rejects_nan_inf_and_nonfinite_keys` |
| **M-I1b** | `mri/certificates.py` | Integer Möbius transform is an exact involution on `Z^{2^n}` and rejects non-strict `int` (`bool`, `float`, `n < 0`) | Baseline coerced `True -> 1`, `1.5 -> 1`, accepted `n < 0` (`1 << -1` ValueError only later), and `verify_weighted_outer_witness` coerced `bool`/`float` weights | Exhaustive proof over all `2^8 = 256` functions on `n=3` + randomized 100-bit integer proof for `n=0..7` + strict-type tests in `test_mi1_mobius_involution_exhaustive_n3_and_random_bigint` & `test_mi1_weighted_outer_rejects_bool_and_float_weights` |
| **M-I1c** | `mri/certificates.py` | Exact Farkas weak duality over `Q`: no dual `(y_eq, y_ub >= 0)` can certify infeasibility of a feasible system, and malformed/non-exact inputs must fail closed | Baseline accepted `float`/`bool` entries, crashed with `IndexError` or ignored trailing columns on ragged rows, ignored `var_lb`/`var_ub` length mismatch, and accepted inverted bounds `lb > ub` | Randomized 50-trial weak-duality check + all counterexamples blocked in `test_mi1_farkas_weak_duality_and_counterexample_hardening` |
| **M-I2** | `mri/lean_gate.py` | Lean 4 comment/string lexer must handle arbitrarily nested `/- ... -/`, string literals `"..."` with escapes, char literals `'\"'`, `*Challenge.lean` `sorry`-only exemption, and Palomar rules | Baseline non-greedy regex `/-.*?-/` broke on `/- a /- b -/ sorry -/`, false-positived on `"sorry"` in strings, missed `debug.skipKernelTC`/`sorryAsAxiom`, and had no Palomar gate | Character-level lexer + unified `audit_palomar_compliance` verified in `test_mi2_lean_gate_nested_comments_strings_char_literals_and_palomar` |
| **M-I3** | `mri/autoresearch_loop.py` | Append-only TSV <-> JSONL parity with strictly finite metrics, validated trust tiers, and no CR/LF/tab injection | Baseline accepted `NaN`/`Inf`, `\r` in descriptions, arbitrary `trust_tier`, and lacked `verify_integrity()` | Hardened + `verify_integrity()` tested in `test_mi3_autoresearch_ledger_finite_and_integrity` |
| **M-I4 / RI I7** | `mri/governance.py` & RI `v0.5.5` | Orthogonal `(E, M, N)` anti-conflation: incomplete semantic bridge (`semantic_bridge_complete=False`) MUST cap validity at `<= M2_EXACT_CERTIFIED`; `M4` requires `FORMAL_KERNEL` + `semantic_bridge_complete=True`; `E3` never upgrades `M` | Baseline `VerificationProfile` had no validator; RI v0.5.4 lacked formal-kernel attestation schema | Enforced in `mri/governance.py` (`test_mi4_verification_profile_anti_conflation`) & upstream RI v0.5.5 `VerificationAttestation` (mutant `i7-semantic-bridge-cap` **KILLED**) |
| **RI I8 / EI E-I1** | RI `v0.5.5` & Global EI `ewk.py` | Text artifacts (`.json`, `.py`, `.lean`, `.tex`, `.bib`, `.md`, `.sh`) must be strict UTF-8 without UTF-16/32 BOMs or NULs | PowerShell 5.1 `Tee-Object` writes UTF-16LE BOM; Python `json.loads(bytes)` silently decodes UTF-16 BOM and `ewk.py` previously skipped NUL-containing files as binary | Enforced in RI `decode_utf8_strict` (mutant `i8-utf16-bom-guard` **KILLED**), Global EI `ewk.py` (`test_guard_rejects_utf16_bom_sh_crlf_and_strict_instruction_inventory`), and `mri/project_lint.py` |
| **EI E-I2 & E-I3** | Global EI `ewk.py` & `mri/project_lint.py` | `.sh` scripts must use LF (no CRLF); `.ewk.json` `strict_instruction_inventory: true` must reject unlisted `.cursorrules`/`CLAUDE.md`/`GEMINI.md` | Found real CRLF bug in `projects/degree-sensitivity/lean-m4/scripts/verify-comparator.sh` and unimplemented `strict_instruction_inventory` flag in `ewk.py` | Fixed `verify-comparator.sh` to LF; implemented & deployed in Global EI `ewk.py` (`9f19b9c`) + `mri/project_lint.py` |

---

## 4. Bug-to-Check Conversion Matrix (All Project A Tier-0..Tier-13 Pitfalls)

Every bug encountered across Tier-0..Tier-13 AND every recurring failure mode from the 9-trial blinded ablation is now enforced programmatically:

| Historical / Ablation Pitfall | Executable Guard / Test |
|---|---|
| PowerShell 5.1 UTF-16LE BOM / mojibake in logs & JSON | Global EI `ewk.py guard` + RI v0.5.5 `decode_utf8_strict` + `mri/project_lint.py` |
| CRLF in `.sh` scripts breaking MLDA/Linux runs | Global EI `ewk.py guard` + `mri/project_lint.py` (caught & fixed `verify-comparator.sh`) |
| Unlisted stray instruction files (`.cursorrules`, `CLAUDE.md`, `GEMINI.md`) | Global EI `ewk.py guard` (`strict_instruction_inventory: true`) + `mri/project_lint.py` |
| `@inproceedings` using `journal=` instead of `booktitle=` in BibTeX | `mri/project_lint.py::lint_bibtex_entries` |
| Local `work/tier*` paths or unverified `Proof sketch`/`TODO` leaking into manuscripts | `mri/project_lint.py::lint_latex_papers` |
| Unaudited Lean `debug.skipKernelTC`, `sorryAsAxiom`, non-standard axioms, nested-comment bypass, string `"sorry"` FP, char `'\"'` lexer bug | `mri/lean_gate.py` + `tests/test_mri_invariants_and_lint.py::test_mi2_*` |
| Conflating `E3` score replay or incomplete-bridge PB proofs (VeriPB) with `M4` kernel verification | RI v0.5.5 `VerificationAttestation` (`I7`) + `mri/governance.py` (`M-I4`) |
| Silent `bool`/`float` coercion, ragged matrices, inverted bounds, or empty-matrix `num_vars=0` in exact Farkas / weighted verifiers | `mri/certificates.py` + `tests/test_mri_invariants_and_lint.py::test_mi1_*` |
