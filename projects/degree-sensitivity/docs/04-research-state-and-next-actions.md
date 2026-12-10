# Project A — DegreeSensitivity: Research State & Next Actions

- **Last Updated**: 2026-12-10 (Tier-4 Complete)
- **Active Stage**: Tier-4 Verified → Ready for Tier-5 (Only 2 Self-Dual Branches Remain: $S_2 = 90$ [$K_2$] & $S_2 = 91$ [$E_{14}$])
- **Privacy Boundary**: Strictly Private Local Repository (NO public push, NO remote sync, NO submission)
- **Compute Priority**: `1. MLDA (gpu51 via wsl -- ssh mlda) > 2. Google Colab > 3. ROSE Cluster 02 (FREE rose QoS) > 4. Local Windows/WSL2`

---

## 1. Current Verified State (`E, M, N` Orthogonal Summary)

### Formally Verified in Lean 4 (`lean-m4/`, 3 Kernels: `con-ron` [17,116 decls] + `nanoda` + `Lean v4.35.0-rc2`, Axioms `[propext, Classical.choice, Quot.sound]`, Zero `sorry`, Zero `native_decide`, Zero External Assumptions)
1. `DegreeSensitivity.layer2_ge_85_deg5_dim14`: $S_2(f) \ge 85$ (preserved historical Farkas certificate) — **`M4`**
2. `DegreeSensitivity.forced_antipode_deg5_dim14`: $f(\mathbf{1}^{14}) = 1$ — **`M4`**
3. `DegreeSensitivity.antipodal_defect_sum_le_two_deg5_dim14`: $89 + S_{13}(f) \le S_2(f)$ (exact identity $12(e+t)+(a-1)(a-2)+R=30$) — **`M4`**
4. `DegreeSensitivity.layer2_ge_89_deg5_dim14`: $S_2(f) \ge 89$ ($|E(G_f)| \le 2$, defect graph $\in \{E_{14}, K_2, 2K_2, P_3\}$) — **`M4`**
5. `DegreeSensitivity.self_dual_reduction_of_layer13_le_one_deg5_dim14`: $S_{13}(f) \le 1 \implies \exists$ pointwise self-dual normalized $(14, 5)$ Boolean function (attributed to Towell `selfdualization.md`) — **`M4`**
6. `DegreeSensitivity.layer2_eq_89_forces_self_dual_deg5_dim14`: $S_2(f) = 89 \implies \forall x, f(!x) = !f(x)$ — **`M4`**
7. `DegreeSensitivity.layer13_le_one_deg5_dim14`: $S_{13}(f) \le 1$ **unconditionally** (eliminates both `P21` [$a=0$] and `P19` [$a=1$] using our **self-contained** Lean 4 proof of Kasami–Tokura `KasamiTokuraRM.lean` + `P19P21CosetRigidity.lean`) — **`M4`**
8. `DegreeSensitivity.full_self_dual_reduction_deg5_dim14`: $\exists$ normalized $(14, 5)$ $f \implies \exists$ **pointwise self-dual** normalized $(14, 5)$ $F$ **unconditionally** — **`M4`**
- **Internal 3-kernel-compatible Lean 4 theorems** (verified under the same 3 axioms):
  - `SelfDualHomology.lean`: `two_adic_fourier_divisibility_deg5_dim14` ($\sum_{T \supseteq U} z_T \equiv 0 \pmod{2^{5-|U|}}$), `self_dual_quintic_boundary_even` ($\partial_4 C = 0 \pmod 2$), `self_dual_slack_eq` ($R = 28 - 12e$), `self_dual_vertex_incidence_deg5_dim14` ($V_i = 36 + 4\delta_i + p_i, U_i = -20 - 4\delta_i - 2p_i$), `self_dual_pair_incidence_deg5_dim14` ($D_{ij} = 8 + 8 \cdot \mathbf{1}_{\{i,j\}\in E_f}$).
  - `KasamiTokuraRM.lean`: `kasami_tokura_low_weight` (elementary coordinate-free proof for $0 < \mathrm{wt}(h) < \frac{7}{4}\cdot 2^{n-r}$).

### VeriPB 3.0.2 Certified Self-Dual Results (`M2_CERTIFIED`, 690 / 690 `s VERIFIED UNSATISFIABLE` with Archived SHA-256 Manifests)
- **Exact 7 Closed 2-Manifold Link Classification** (`certify_tier4_sphere_links.py`): For any anomaly-free isolated coordinate $i$ ($\delta_i=0$) and any isolated vertex $j \in V_i$ ($\delta_j=0$) in a triangle-free defect graph, $\partial_4 C = 0 \pmod 2$ forces $d_{\{a,b,c\}} \le 2$ for all 286 triples and classifies $\mathcal{L}_j$ into **exactly 7** closed triangulated 2-manifolds ($\chi = +2$, all deg $\in \{4, 5\}$): 6 triangulated 2-spheres ($v \in \{6, 7, 8, 9, 10, 12\}$; $v=11$ impossible) + $K_6 \sqcup K_6$ ($\mathbb{R}P^2 \sqcup \mathbb{R}P^2$).
- **$E_{14}$ ($S_2 = 91$) Anomaly-Covering Theorem (`14 / 14` VeriPB, 57s)**: No coordinate can be anomaly-free on $E_{14}$; every coordinate must be covered by at least one anomalous odd Fourier coefficient.
- **Complete Elimination of $S_2 = 89$ $\implies S_2(f) \ge 90$ (`676 / 676` VeriPB)**:
  - **$S_2 = 89, P_3$**: `189 / 189` orbits certified `s VERIFIED UNSATISFIABLE` (2m 54s, 0 timeouts).
  - **$S_2 = 89, 2K_2$ Case A ($\delta_i = 0$)**: `337 / 337` orbits certified `s VERIFIED UNSATISFIABLE` (0 timeouts).
  - **$S_2 = 89, 2K_2$ Case B ($\delta_i = 1$, defect-vertex derivative)**: 2-line identity $2\sum_{u \ne w^*} t_{u, w^*} = \deg_B(w^*) \le 12$ forces $\ge 4$ isolated vertices with $t_{u, w^*} = 0$, again yielding the exact 7 closed 2-manifolds (`150` orbits): `126 / 150` base + `24 / 24` enhanced with exact 35-variable sparse weight-5 ternary bounds (cross-checked 1,287/1,287 against FWHT with 0 mismatches) = `150 / 150` certified `s VERIFIED UNSATISFIABLE` (1m 27s, 0 timeouts).
- **Important Evidence Boundary**: The 690 VeriPB refutations are `M2_CERTIFIED` (independent VeriPB 3.0.2 verification); the semantic equivalence between the Boolean equations and Python-generated `.opb` files + orbit classification has not yet been formalized inside Lean 4.

### Competitive Breakthrough Check (`P1`) & Preserved Negative Results
- **Higher-Degree Weighted Compositions ($D = 6, 7, 8$)**: `audit_tier4_p1_weighted_d678.py` verified that all 6 smallest-$m$ LP-feasible candidates pass **exact integer block-symmetrized feasibility**, notably $D = 8, w = (2^9, 1^2)$ ($m = 11$, self-recursive $\Phi_{\text{Kush}} \approx 1.0056 > 1$, 646 Möbius variables) and $D = 8, w = (2^9, 1^3)$ ($m = 12$, direct $s = 30 > 8^{\log_3 6} \approx 29.73$); bounded 15s full Boolean MILPs timed out (`OPEN`).
- **$w = (2, 1^{11}), D = 5$**: Layer-capped cubic derivative OPB (`2,101` binary vars) remains `OPEN`.
- **Rejected Numerical Evidence**: Floating-point Terwilliger PSD cutting planes (`1e-7`) remain rejected (`M0`) and excluded from all claims.

---

## 2. Recovery Points & Key Files
- Lean 4 3-kernel suite (8 theorems): `projects/degree-sensitivity/lean-m4/` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `DegreeSensitivity/SelfDualHomology.lean`, `DegreeSensitivity/P19P21CosetRigidity.lean`, `DegreeSensitivity/KasamiTokuraRM.lean`)
- 3-kernel log: `projects/degree-sensitivity/work/tier4-p19-selfdual/mlda_3kernel_8theorems.log`
- VeriPB SHA-256 manifests (690 proofs):
  - `work/tier4-e14-complete/mlda_e14_veripb_manifest.txt` (14)
  - `work/tier4-s89-p3-complete/mlda_p3_189_veripb_manifest.txt` (189)
  - `work/tier4-s89-2k2-complete/mlda_2k2A_337_veripb_manifest.txt` (337)
  - `work/tier4-s89-2k2-caseB/mlda_2k2B_150_veripb_manifest.txt` (150)
- Private manuscript: `projects/degree-sensitivity/paper/main.tex`, `projects/degree-sensitivity/paper/references.bib`
- Tier-4 report: `projects/degree-sensitivity/outputs/tier4-selfdual-reduction-report.md`
- Tier-4 scripts & tests: `experiments/audit_tier4_p19_and_selfdual.py`, `experiments/certify_tier4_sphere_links.py`, `experiments/certify_tier4_s89_p3.py`, `experiments/certify_tier4_s89_2k2.py`, `experiments/certify_tier4_s89_2k2_caseB.py`, `experiments/certify_tier4_s89_2k2_caseB_wt5.py`, `experiments/audit_tier4_p1_weighted_d678.py`, `tests/test_tier4_p19_and_homology.py`

---

## 3. Tier-5 Next Actions
1. **P0 — Attack the Final Non-Empty Defect Branch $S_2 = 90$ ($K_2$, $R = 16$)**:
   - Certify all $K_2$ orbits across the 7 closed 2-manifold links (proving no anomaly-free isolated coordinate exists on $K_2$ as well!), and analyze single-anomaly / low-anomaly coordinate derivatives ($R_i \in \{2, 4\}$) to eliminate $S_2 = 90$ and reduce the entire problem to the **sole empty-defect-graph self-dual branch $E_{14}$ ($S_2 = 91$)**!
2. **P0 — Coordinate Anomaly-Covering Obstruction on $E_{14}$ ($S_2 = 91, R = 28$)**:
   - Leverage our certified $E_{14}$ Anomaly-Covering Theorem (all 14 coordinates must be covered by anomalous odd Fourier coefficients) together with Towell's 10-coordinate/empty-pair reductions and single-anomaly ($R_i = 2$) derivative OPBs!
3. **P1 — Competitive Breakthrough Search on $D = 8, w = (2^9, 1^2)$ ($m = 11$, self-recursive $\Phi_{\text{Kush}} > 1$) & $w = (2, 1^{11}), D = 5$**:
   - Deploy GPU RRR / RoundingSat + integer weighted Fourier-Parseval bounds on $D = 8, w = (2^9, 1^2)$ ($m = 11$) to test for an actual Kushilevitz breakthrough!
4. **P2 — Formalize Semantic Encoding / $S_2 = 89$ Elimination & Compile Paper PDF**:
   - Consider Lean 4 formalization of the 7-manifold link classification (or `pblean`-free certificate checker) and compile `paper/main.tex` to PDF once a TeX distribution is installed.
