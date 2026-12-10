# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-11 (Tier-6 Checkpoint — All Errata Resolved, Split Paper A & Paper B Compiled, Weighted Granular `D=6 w=(2^3,1^{10})` Certified, 19-Theorem Lean 4 Suite Authored [15 `M4` Verified + 3 Built in Lean 4.35 + 1 Ready Pending MLDA VPN Reconnection])
- **Active Stage**: Tier-6 Local Verification Complete; Final 19-Theorem 3-Kernel `comparator` Run Pending MLDA VPN Reconnection (`gpu51.dynip.ntu.edu.sg`)
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### A. Formally Verified in Lean 4 (`lean-m4/`)
- **15 Unconditional 3-Kernel `M4` Theorems** (`con-ron` [17,585 decls] + `nanoda` + `Lean v4.35.0-rc2`, axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`, zero `native_decide`; archived in `work/tier5-lean/mlda_3kernel_tier5.log`):
  1. `layer2_ge_85_deg5_dim14` — **`M4`**
  2. `forced_antipode_deg5_dim14` — **`M4`**
  3. `antipodal_defect_sum_le_two_deg5_dim14` — **`M4`**
  4. `layer2_ge_89_deg5_dim14` — **`M4`**
  5. `self_dual_reduction_of_layer13_le_one_deg5_dim14` (attributed to Towell) — **`M4`**
  6. `layer2_eq_89_forces_self_dual_deg5_dim14` — **`M4`**
  7. `layer13_le_one_deg5_dim14` (self-contained `KasamiTokuraRM.lean` with exact `codim = r - 2` + `P19P21CosetRigidity.lean`) — **`M4`**
  8. `full_self_dual_reduction_deg5_dim14` — **`M4`**
  9. `recursive_d8_rational_exponent_cert` — **`M4`**
  10. `heterogeneous_recurrence_growth` — **`M4`**
  11. `weighted_d8_no_2_9_1_poly` — **`M4`**
  12. `covering_12_5_2_ge_9` — **`M4`**
  13. `s2_eq_90_exists_isolated_clean_pair` — **`M4`**
  14. `s2_eq_91_exists_low_anomaly_pair` — **`M4`**
  15. `clean_pair_euler_derivative_identity` — **`M4`**
- **4 New Tier-6 Theorems Exported in `Challenge.lean` / `Solution.lean` / `comparator.json` (15 → 19)**:
  16. `general_heterogeneous_recursive_separation` (`WeightedNoGoAndRecursive.lean`) — **Compiled cleanly in Lean 4.35 on MLDA**; 3-kernel `comparator` pending MLDA VPN reconnection.
  17. `local_parseval_energy_identity` (`CleanPairRigidity.lean`: $E_i = 54 + 8\delta_i + 6p_i + R_i$ and $|\{x : f(x) \ne f(x \oplus e_i)\}| = 64 E_i$) — **Compiled cleanly in Lean 4.35 on MLDA**; 3-kernel `comparator` pending MLDA VPN reconnection.
  18. `universal_weighted_euler_derivative_identity` (`CleanPairRigidity.lean`: defect-corrected $\chi_r(S)$ with $\varepsilon_{ik} + \varepsilon_{jk}$ and universal $2 \mid d_r(e)$) — **Compiled cleanly in Lean 4.35 on MLDA**; 3-kernel `comparator` pending MLDA VPN reconnection.
  19. `weighted_d6_no_2_3_1_10_poly` (`WeightedGranularNoGo.lean`: pure-integer $M = 1296$ Weighted Fourier Granularity No-Go for $D = 6, w = (2^3, 1^{10})$) — **`M2_CERTIFIED` in exact-$\mathbb{Q}$ Python (`1024 ≥ 1102`)**; Lean 4 module fixed after removing `dualWeight13` match splitter and ready for MLDA build + 3-kernel `comparator` once VPN reconnects (`work/tier6-lean/run_mlda_lean6.sh`).

### B. Exact Rational, Combinatorial, and `VeriPB` Certified Results (`M2_CERTIFIED` / `M3`)
- **Weighted Granular Parseval–Farkas Exclusion of $D = 6, w = (2^3, 1^{10})$ (`M2_CERTIFIED`)**: Independently verified all 15 dual weights, all 16 bi-graded Krawtchouk block identities, pure-integer multiplier `M = 1296`, and exact contradiction `1024 ≥ 1408 - 306 = 1102` (`experiments/audit_tier6_weighted_granular.py`).
- **Exact Rational Bi-Graded Farkas Refutation of $D = 12, w = (3^6, 2^7)$ (`M2_CERTIFIED`)**: $\frac{4093}{5899} \le F(\mathbf{1}^{13}) \le \frac{53}{70}$.
- **Exhaustive 7-Manifold Classification & Euler Range Audit (`M3`)**: Independently confirmed exactly 7 non-isomorphic closed 2-manifolds ($\chi = 2$, links in $\{C_4, C_5\}$, $v \le 12$), all 7 satisfying $\chi(K[S]) \in [-1, 3]$ across all $2^v$ subsets ($J_{51}$, $J_{17}$, and Icosahedron attain both extremes $-1$ and $+3$, locking 16, 32, and 100 truth-table 4-tuples respectively), and exactly **45 non-isomorphic `(Manifold K, Defect Edge)` orbits** on $S_2 = 90$ (`experiments/audit_tier6_manifolds_euler.py`, `experiments/attack_tier6_s90_clean_pair_lock.py`).
- **4-Component Walsh Booleanity Classification (`M3`)**: Exhaustively verified all 16 truth tables (`|D|=1`: 2 locked; `|D|=1/2`: 8 with `ABC = -D/4`; `D=0`: 6) and all 4 quadratic identities.
- **746 / 746 `VeriPB 3.0.2` Certified Refutations (`M2_CERTIFIED`, Semantic Bridge Open)**: 676 for $S_2 = 89$, 56 for full-anomaly-covering $S_2 = 90$, 14 for full-anomaly-covering $S_2 = 91$.

### C. Competitive & Errata Audit (Completed)
- **Eriksson (`ARR-2026-783NR17VBE9XSVWM`, 2026-12-10)**: Full audit completed (`docs/05-competitive-audit-arr2026.md`). Uniform $2^d$-granular Parseval & `247 → 29` profile count explicitly attributed to Eriksson & Towell; our Track A (unconditional self-dualization, Clean Pair 2-manifolds, Euler derivative identities, Local Parseval Energy) and Track B (arbitrary-ratio budget-tree separation, non-uniform Weighted Fourier Granularity $2^{\sum(w_i - 1)} \mid z_T$, weighted No-Go theorems) go strictly beyond `ARR-2026`.
- **All 5 Tier-5 Manuscript Errata Fixed** (`docs/paper-to-lean-correspondence.md`): Kasami–Tokura `codim = r - 2` (already exact in `KasamiTokuraRM.lean`!), defect-edge correction $\varepsilon_{ik} + \varepsilon_{jk}$ in Universal Weighted Euler Identity, 3-line algebraic kill for $C(12,5,2) \ge 9$, Table 1 `χ(K[S]) ∈ [-1, 3]`, clear `M1`/`M2`/`M4` epistemic separation, and accurate AI-assisted review disclosure.

### D. Remaining Open Frontiers
- **Track A ($B_5 \in \{13, 14\}$ — OPEN)**: Non-full-covering self-dual branches on $S_2 = 90$ ($K_2, R = 16$, 45 Clean Pair manifold-defect orbits) and $S_2 = 91$ ($E_{14}, R = 28$, low-anomaly pairs $R_{ij} \le 2$).
- **Track B (Heterogeneous Composition — 4 Live Candidates OPEN)**:
  1. `D = 5, w = (2^1, 1^{11})` — narrowed to **7 coupled integer slice profiles**, $\sum u_T^2 \le 36$, granular LP `224..254 / 256`
  2. `D = 6, w = (3^1, 1^{13})` — granular LP `880.6 / 1024`
  3. `D = 8, w = (2^8, 1^5)` — granular LP `10956 / 16384`
  4. `D = 8, w = (2^8, 1^6)` — granular LP `13386 / 16384`

---

## 2. Recovery Points & Key Files
- **Split Private Manuscripts (Compiled PDFs!)**:
  - Paper A: `projects/degree-sensitivity/paper-A/main.tex`, `paper-A/references.bib`, `paper-A/main.pdf` (177 KB)
  - Paper B: `projects/degree-sensitivity/paper-B/main.tex`, `paper-B/references.bib`, `paper-B/main.pdf` (145 KB)
- **Audits & Correspondence**: `docs/05-competitive-audit-arr2026.md`, `docs/paper-to-lean-correspondence.md`
- **Lean 4 19-Theorem Suite & MLDA Runner**: `lean-m4/` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `DegreeSensitivity/WeightedGranularNoGo.lean`, `DegreeSensitivity/WeightedNoGoAndRecursive.lean`, `DegreeSensitivity/CleanPairRigidity.lean`) + `work/tier6-lean/run_mlda_lean6.sh`
- **Tier-6 Scripts & Outputs**: `experiments/audit_tier6_weighted_granular.py`, `experiments/attack_tier6_trackA_and_trackB.py`, `experiments/audit_tier6_manifolds_euler.py`, `experiments/attack_tier6_s90_clean_pair_lock.py`, `experiments/audit_tier6_trackB_exact_lp.py`, `tests/test_tier6_granular_and_errata.py`, `outputs/tier6-granular-and-papers-report.md`

---

## 3. Immediate Next Actions (Upon MLDA VPN Reconnection → Tier-7)
1. **Immediate (2 min upon VPN reconnect)**: Run `work/tier6-lean/run_mlda_lean6.sh` on MLDA to finish compiling `WeightedGranularNoGo.lean` and obtain the full 19-theorem 3-kernel (`con-ron` + `nanoda` + Lean 4.35) verification transcript `work/tier6-lean/mlda_3kernel_tier6.log` (promoting Theorems 16–19 to full `M4`!).
2. **Track A ($S_2 = 90$ Clean Pair 4-Component Walsh Lift)**: Exploit the 45 `(Manifold K, Defect Edge)` orbits + 4-component Booleanity (`A, B, C, D` with `D` fixed by `K`, locked `|D|=1` 4-tuples, and `E_i = 54 + 8 δ_i + 6 p_i + R_i`) to attack $S_2 = 90$ directly!
3. **Track B (Resolve `D = 5, w = (2^1, 1^{11})`)**: Only 7 coupled integer slice profiles remain with `n = 11` cubic difference $\Delta = F_1 - F_0$ (`∑ u_T^2 ≤ 36`), making `D = 5, w = (2^1, 1^{11})` directly attackable via integer-spectral PB/SAT certification or witness search!
