# Project A — DegreeSensitivity: Tier-2 Milestone Report
# End-to-End `M4` Forced Antipode Theorem, Exact `S_2 ≥ 86` via Graph-Tracked Recursive Restriction, and Native PB/VeriPB Evaluation

- **Date**: 2026-12-10
- **Stage**: Tier-2 Autonomous Mathematics Research (Private Local Repository — NO public release/push)
- **Target Problem**: Sensitivity vs. Real Multilinear Polynomial Degree ($B_5 \in \{13, 14\}$; Kushilevitz barrier $\alpha_0 = \log_3 6 \approx 1.63093$)
- **Compute Used**: Local Windows (`kooki` Python 3.12) + MLDA `gpu51` ($\le 20$ CPU cores, 0 GPUs; Lean 4 `v4.35.0-rc2` + `con-ron` + `nanoda`, `RoundingSat 2`, `VeriPB 3.0.2`, `drat-trim` / `lrat-check`).

---

## 1. Executive Summary & Orthogonal `(E, M, N)` Verification Ledger

Following the Tier-2 Third-Party Expert Mandate, research effort was shifted entirely from MRI infrastructure expansion to mathematical structure, exact certificates, and end-to-end Lean 4 formalization along the pipeline:
$$\text{Forced Antipode (M4)} \longrightarrow \text{240 Layer Profiles Audit} \longrightarrow \text{Sparse Defect Graph } G_f \text{ (114 Graphs)} \longrightarrow \text{Graph-Tracked } 14\to 13\to 12 \text{ Cascade}.$$

| Deliverable / Mathematical Result | Engineering (`E`) | Math Validity (`M`) | Novelty (`N`) | Independent Verification Evidence |
| --- | :---: | :---: | :---: | --- |
| **Theorem 1: Forced Antipode Theorem for `(14, 5)`** (`f(1^{14}) = true` for every normalized `(14, 5)` Boolean function) | `E3` | **`M4_KERNEL_VERIFIED`** | **`N3_CANDIDATE_ORIGINAL`** | `lean-m4/Solution.lean` (`2090` jobs) + **`lake comparator`**: **`con-ron`** (`accepted 15786 declarations --verified`), **`nanoda`** (accepted), **`Lean default kernel`** (accepted); axioms `[propext, Classical.choice, Quot.sound]` only; zero `sorry`, zero `native_decide`. |
| **Theorem 2: Unconditional Layer-2 Bound `S_2(f) ≥ 85`** (eliminates the unique `S_2 = 84` integer profile; forces $|E_f| \le 6$ and $\ge 2$ isolated vertices) | `E3` | **`M4_KERNEL_VERIFIED`** | **`N3_CANDIDATE_ORIGINAL`** | `lean-m4/Solution.lean` (`DegreeSensitivity.layer2_ge_85_deg5_dim14`), passed all 3 kernels (`con-ron`, `nanoda`, `Lean`) + `lake comparator`; standard axioms only. |
| **Theorem 3: Sharp Layer-2 Bound `S_2(f) ≥ 86`** (eliminates `S_2 = 85` completely via Graph-Tracked `14 → 13 → 12` Recursive Restriction Double-Counting; forces $|E_f| \le 5$ and $\ge 4$ isolated vertices) | `E3` | **`M2_EXACT_CERTIFIED`** | **`N3_CANDIDATE_ORIGINAL`** | `outputs/s2-ge-86-m2-certificate.json`: zero-float `fractions.Fraction` verification of Stage 1 (3 certs), Stage 2 (20/20 rejected 13-var splits Farkas-certified $\implies n_2 + n_3 = 0 \implies G_f = 6K_2 \sqcup 2K_1$), Stage 3 (2 direct 12-var certs $S_{11} \le 5 \implies 66 \le 65$, contradiction) in `12.03s`. |
| **Complete 240-Profile & 114-Defect-Graph Classification** (`240 → 150 → 134` profiles; `594 → 449 → 401` `(profile, G_f)` pairs) | `E3` | `M1_SOLVER_REPORTED` (exact integer enumeration + HiGHS LP/MILP filter; `S_2=84, 85` upgraded to `M4`/`M2`) | `N3_CANDIDATE_ORIGINAL` (method) | `work/tier2-profile-audit/tier2_240_profile_audit.json`, `work/tier2-defect-graph/graph_tracked_14_13_12_results.json`. |
| **Unique Integer Profile Collapse for `w = (2, 1^{11}), D = 5`** (the unique remaining non-trivial $D = 5$ weighted composition collapses to 1 exact `(S0, S1)` pair) | `E3` | `M1_SOLVER_REPORTED` (coupled degree-3 derivative LP + exact integer enumeration) | `N2_NEW_REDUCTION` | `work/tier2-defect-graph/weighted_2_1_11_integer_audit.json`: 6 integer pairs $\to$ **1** coupled-LP survivor (`S0=[0,11,55,120,175,225,237,155,45,0,0,1]`, `S1=[1,11,27,15,13,141,321,317,150,28,0,0]`). |
| **Native OPB + RoundingSat 2 + VeriPB 3.0.2 Pipeline** (calibrated on `(7, 3)` UNSAT & `(9, 4)` SAT) | `E3` | **`M2_EXACT_CERTIFIED`** (on calibrations); `M0_HEURISTIC` (timeouts on $n \ge 10$) | `N1_INFRA_VALIDATION` | `(7, 3)` UNSAT solved in `0.023s` (`9.8 KB` proof) $\to$ **`VeriPB 3.0.2`: `s VERIFIED UNSATISFIABLE`**; `(9, 4)` SAT verified exact `deg=4, s=9` in `51.86s`. |

---

## 2. P0 Achievement #1: End-to-End 3-Kernel Lean 4 Formalization (`M4_KERNEL_VERIFIED`)

We built the standalone Palomar-compatible Lean 4 project in `projects/degree-sensitivity/lean-m4/` (`leanprover/lean4:v4.35.0-rc2`, reusing the 8 verified core modules from `[Wei2026]` with explicit attribution and adding our original modules `ForcedAntipodeCertData.lean`, `ForcedAntipodeGraph.lean`, `ForcedAntipodeTheorem.lean`, plus minimal pure-Mathlib `Challenge.lean` and `Solution.lean`).

### 2.1 Advertised Trusted Statements (`lean-m4/Challenge.lean`)
Both theorems are stated using only standard Mathlib primitives (`Fin`, `Finset`, `MvPolynomial`, `sInf`), with zero internal definitions exposed:
1. `DegreeSensitivity.layer2_ge_85_deg5_dim14`:
   $$\forall f : \mathrm{BooleanFun}\;14,\; \deg(f) \le 5 \to f(0) = \mathrm{false} \to (\forall i,\; f(e_i) = \mathrm{true}) \to 85 \le |\{x \in L_2 : f(x) = \mathrm{true}\}|.$$
2. `DegreeSensitivity.forced_antipode_deg5_dim14`:
   $$\forall f : \mathrm{BooleanFun}\;14,\; \deg(f) \le 5 \to f(0) = \mathrm{false} \to (\forall i,\; f(e_i) = \mathrm{true}) \to f(1^{14}) = \mathrm{true}.$$

### 2.2 Six Pure-Integer Balanced-`BinTree` Certificates (`ForcedAntipodeCertData.lean`, 57 KB)
All 6 certificates (`s2Ge85Cert`, `faStep1aCert`, `faStep1bCert`, `faStep2aCert`, `faStep2bCert`, `faStep3Cert`) were exported by `experiments/export_forced_antipode_lean_certs.py` and verified inside the Lean kernel in **12 seconds**:

| Certificate | Engine | Steps | Max Digits | Proven Bound vs. Strict Target |
| --- | --- | :---: | :---: | --- |
| `s2Ge85Cert` | `BinoStep` ($J=[2..7]$) | 122 | 33 | $p(2) \ge 0.92913312 > 84/91 \approx 0.92307692 \implies S_2 \ge 85$ |
| `faStep1aCert` | `BinoStep` ($J=[2..4]$) | 55 | 10 | $p(2) \ge 0.99387299 > 90/91 \approx 0.98901099 \implies S_2 = 91$ |
| `faStep1bCert` | `BinoStep` ($J=[2..4]$) | 17 | 7 | $-p(13) \ge -0.03953202 > -1/14 \approx -0.07142857 \implies S_{13} = 0$ |
| `faStep2aCert` | `BinoStep` ($J=[2..7]$) | 108 | 16 | $p(3) \ge 0.61486416 > 223/364 \approx 0.61263736 \implies S_3 \ge 224$ |
| `faStep2bCert` | `BinoStep` ($J=[2..7]$) | 103 | 14 | $-p(3) \ge -0.61705358 > -225/364 \approx -0.61813187 \implies S_3 \le 224$ |
| `faStep3Cert` | `PsdBinoStep` (5 integer PSD vectors) | 208 | 50 | $m(3,4,3) - m(3,3,2) \ge -0.12821646 > -6161/48048 \approx -0.12822594$ |

### 2.3 Three-Kernel Comparator Transcript (MLDA `gpu51`)
- `lake build`: `Build completed successfully (2093 jobs).` (`ForcedAntipodeCertData`: 12s; `ForcedAntipodeGraph`: 2.7s; `ForcedAntipodeTheorem`: 31s; `Solution`: 2.5s).
- `#print axioms`:
  - `'DegreeSensitivity.layer2_ge_85_deg5_dim14' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'DegreeSensitivity.forced_antipode_deg5_dim14' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `scripts/verify-comparator.sh`:
  - `con-ron: accepted 15786 declarations (--verified)` $\to$ `con-ron kernel accepts the solution`
  - `nanoda kernel accepts the solution`
  - `Lean default kernel accepts the solution`
  - **`Your solution is okay!`**

---

## 3. P0 Achievement #2: Exact Proof of `S_2(f) ≥ 86` via Graph-Tracked Recursive Restriction Double-Counting (`M2_EXACT_CERTIFIED`)

### 3.1 Independent Verification of the 240 Integer Profiles & 114 Defect Graphs
1. **240 Integer Profiles** (`experiments/run_tier2_profile_audit.py`): Independently reproduced the third-party expert's exact count of `240` integer profiles ($S_0=0, S_1=14, S_{14}=1$):
   - $S_2 = 84$: 1 profile (`S_3=178, S_13=0`) — **eliminated unconditionally (`M4`)** by `layer2_ge_85_deg5_dim14`.
   - Terwilliger LP (`J=[2..12]`) reduces `240 → 150` profiles (eliminating 90 profiles); antipodal transform $g(x)=1-f(\mathbf{1}-x)$ preserves LP symmetry (`0` additional kills at LP level alone, identifying `7` self-dual profiles and `11` non-self-dual antipodal pairs).
2. **114 Non-Isomorphic Sparse Defect Graphs $G_f$** (`0 ≤ |E_f| ≤ 6`, exact match to OEIS A002905: `1, 1, 2, 5, 11, 26, 68`):
   - $|E_f| = 0$: 1 graph (14 isolated); $|E_f| = 1$: 1 (12 iso); $|E_f| = 2$: 2 (10–11 iso); $|E_f| = 3$: 5 (8–11 iso); $|E_f| = 4$: 11 (6–10 iso); $|E_f| = 5$: 26 (4–10 iso); $|E_f| = 6$: 68 (2–10 iso).

### 3.2 Proof of Theorem 3 (`S_2(f) ≥ 86`, Zero Symmetry Assumption)
Suppose for contradiction that a normalized $(14, 5)$ Boolean function $f$ has $S_2(f) = 85$ (so $|E_f| = 6$, and $f(1^{14}) = 1$ by Theorem 1).
1. **Stage 1 ($n = 14$, 3 exact rational certificates)**: Exact Farkas proves $S_{13}(f) = 0$ and $S_3(f) = 186$, uniquely fixing the self-dual layer profile:
   $$S_{85} = (0, 14, 85, 186, 150, 76, 567, 1716, 2436, 1926, 851, 178, 6, 0, 1).$$
2. **Stage 2 ($n = 13$, 20 exact Farkas infeasibility certificates)**: For every vertex $u \in [14]$ of degree $\delta_u = \deg_{G_f}(u) \in \{0,\dots,6\}$, both $f_0^{(u)}(y) = f(x_u = 0, y)$ and $g_1^{(u)}(y) = 1 - f(x_u = 1, \mathbf{1} - y)$ are normalized $(13, 5)$ Boolean functions (since $S_{13}(f) = 0 \implies S_{12}(f_1^{(u)}) = 0$). Exact 13-variable Terwilliger Farkas certificates eliminate all `20` non-surviving integer splits across $\delta \in \{0,\dots,6\}$, leaving:
   - $\delta \in \{4, 5, 6\}$: **0 survivors** ($n_4 = n_5 = n_6 = 0$),
   - $\delta \in \{0, 1, 2, 3\}$: **unique** 13-var profile per degree, with $S_3(f_0^{(u)}) = 141, 147, 152, 158$ and $S_{12}(f_0^{(u)}) = \delta$ respectively!
   Summing $S_3(f_0^{(u)})$ over all 14 coordinates via exact double counting $\sum_{u=1}^{14} S_3(f_0^{(u)}) = 11 \cdot S_3(f) = 2046$ and $\sum_u \delta_u = 2|E_f| = 12$:
   $$2046 = 141(n_0 + n_1 + n_2 + n_3) + 6(n_1 + 2n_2 + 3n_3) - (n_2 + n_3) = 1974 + 72 - (n_2 + n_3) = 2046 - (n_2 + n_3)$$
   $$\implies n_2 = n_3 = 0,\qquad n_1 = 12,\qquad n_0 = 2 \implies G_f = 6 K_2 \sqcup 2 K_1!$$
   (67 of the 68 six-edge defect graphs are eliminated in 4 lines of elementary arithmetic; moreover $S_{12}(f_0^{(u)}) = \delta_u$ forces the antipodal defect graph $H_f$ to also be a 6-matching on the exact same 12 non-isolated vertices.)
3. **Stage 3 ($n = 12$, 2 direct exact rational certificates)**: Pick either isolated vertex $u$ ($\delta_u = 0$). Its restriction $f_0^{(u)}$ has the unique profile `S13_ISO` ($S_{11} = 33, S_{12} = 0, S_{13} = 0$), and every remaining vertex $w \ne u$ retains degree $\delta_w \in \{0, 1\}$ in $G_f - u$. Hence every 12-variable restriction $h_w = f_{00}^{(u, w)}$ is a normalized $(12, 5)$ Boolean function with $S_2(h_w) \in \{60, 61\}$ and $S_{12}(h_w) = 0$. Two direct 12-variable exact Farkas bounds prove:
   - $S_2 = 60, S_{12} = 0 \implies p(11) \le 0.42409 < 6/12 \implies S_{11}(h_w) \le 5$,
   - $S_2 = 61, S_{12} = 0 \implies p(11) \le 0.48755 < 6/12 \implies S_{11}(h_w) \le 5$.
   Summing over all 13 vertices $w \ne u$:
   $$66 = 2 \cdot 33 = 2 \cdot S_{11}(f_0^{(u)}) = \sum_{w \ne u} S_{11}(h_w) \le 13 \cdot 5 = 65 \quad \text{(Contradiction!).} \quad \blacksquare$$

All 25 exact rational certificates are stored and verified zero-float in `projects/degree-sensitivity/outputs/s2-ge-86-m2-certificate.json` (`12.03s`).

### 3.3 Full Graph-Tracked `14 → 13 → 12` Cascade Across All 150 Profiles × 114 Defect Graphs (MLDA 20 Cores, `201.35s`)

| $S_2$ | $|E_f|$ | Defect Graphs | Profiles: LP14 $\to$ L1 (`14→13`) $\to$ L2 (`14→13→12`) | `(Profile, G_f)` Pairs: In $\to$ L1 $\to$ L2 |
| :---: | :---: | :---: | :---: | :---: |
| 85 | 6 | 68 | `1 → 1 → 0` (**ELIMINATED, `M2`**) | `68 → 1 → 0` |
| 86 | 5 | 26 | `5 → 5 → 4` (`S_3=193, S_13=1` killed `0/26`) | `130 → 102 → 78` |
| 87 | 4 | 11 | `14 → 12 → 10` (4 profiles killed) | `154 → 121 → 109` |
| 88 | 3 | 5 | `21 → 20 → 18` (3 profiles killed) | `105 → 96 → 89` |
| 89 | 2 | 2 | `28 → 25 → 23` (5 profiles killed) | `56 → 50 → 46` |
| 90 | 1 | 1 | `37 → 36 → 36` (1 profile killed) | `37 → 36 → 36` |
| 91 | 0 | 1 | `44 → 43 → 43` (1 profile killed) | `44 → 43 → 43` |
| **Total** | | **114** | **`150 → 142 → 134` (16 killed)** | **`594 → 449 → 401` (-32.5%)** |

---

## 4. P1 Progress: Weighted Composition `w = (2, 1^{11}), D = 5` & Native PB/VeriPB Evaluation

### 4.1 Coupled Degree-3 Derivative LP Collapse for `w = (2, 1^{11}), D = 5`
Splitting $F(x_1, y) = F_0(y) + x_1 \Delta(y)$ with $\deg(F_0) \le 5$ and $\deg(\Delta) \le 3$ on $y \in \{0, 1\}^{11}$, our coupled $(F_0, F_1)$ 11-variable Terwilliger LP (`experiments/probe_weighted_2_1_11_coupled_terw.py`, `10.18s`) proves:
- $S_0[2] \ge 54.309 \implies S_0[2] = 55$, $S_1[1] = 11$, $S_0[11] = 1$, $S_1[11] = 0$.
- Exact integer enumeration yields **6** integer `(S0, S1)` pairs, of which **ONLY ONE** survives the coupled LP (`experiments/audit_weighted_2_1_11_integers.py`, `4.30s`):
  - `S0 = [0, 11, 55, 120, 175, 225, 237, 155, 45, 0, 0, 1]`
  - `S1 = [1, 11, 27,  15,  13, 141, 321, 317, 150, 28, 0, 0]`
  (Composing with `NAE_3` lands exactly on the self-dual $S_2 = 91$ profile `[0,14,91,234,312,364,819,1716,2184,1638,689,130,0,0,1]`.)
- **Diagnostic Negative Result**: An unconstrained degree-3 $\Delta \in \{-1,0,1\}$ with the exact layer sums `DS = S1 - S0` DOES exist (found by HiGHS MILP in `13.70s`, `220` vars), **but violates the support bound on layer 4** ($N_+(L_4) = 23 > S_1[4] = 13$, $N_-(L_4) = 185 > S_0[4] = 175$). Adding $N_+(L_k) \le S_1[k]$ keeps the LP relaxation feasible (`6.12s`), while HiGHS MILP times out at `60s` without finding any solution (`status=1`).

### 4.2 Certified SAT (CNF/DRAT) vs. Native Pseudo-Boolean (OPB / RoundingSat 2 / VeriPB 3.0.2)
We implemented the exact shift-derivative equivalence ($\deg_w(f) \le D \iff \Delta_S f(y) = 0$ for all minimal forbidden $S$ and $y \cap S = \emptyset$, unit-tested in `tests/test_tier2_theorems.py`) in `src/degsens/certified_sat.py` and deployed `drat-trim`, `lrat-check`, `RoundingSat 2` (with SoPlex 7.1.6), and Rust `VeriPB 3.0.2` on MLDA:

| Instance | Native `.opb` Size | CNF Totalizer Size | Bloat Factor | RoundingSat 2 + VeriPB 3.0.2 Outcome |
| --- | :---: | :---: | :---: | --- |
| `(7, 3)` UNSAT ($B_3=6$) | `34 KB` (288 cons) | — | — | **`0.023s` UNSAT** (`--lp=1`, `9.8 KB` proof) $\to$ **`VeriPB 3.0.2`: `s VERIFIED UNSATISFIABLE` (`M2`)** |
| `(9, 4)` SAT ($B_4=9$) | `515 KB` (2,026 cons) | `55 MB` | `107×` | **`51.86s` SAT** $\to$ **Exact integer Möbius verified (`deg=4, s=9`, `M2`)** |
| `(10, 4)` UNSAT ($B_4=9$) | `2.09 MB` (8,075 cons) | `240 MB` | `115×` | Timeout (`120s` `--lp=0`; `60s` `--lp=1`, SoPlex `WSVECS04` conditioning warnings) |
| `D=7 w=(3,2^4,1^5)` | `1.22 MB` (5,307 cons) | `147 MB` | `121×` | Timeout (`180s` `--lp=0`; `60s` `--lp=1`; partial proof `s VERIFIED NO CONCLUSION` $\to$ remains `M1` from Tier-1 HiGHS) |
| `D=5 w=(2,1^{11})` pinned | `28.8 MB` (71,966 cons) | `4.9 GB` | `170×` | Timeout (`180s` `--lp=0`) |
| `D=8 w=(3,2^6,1^4)` | `4.63 MB` (15,308 cons) | `655 MB` | `141×` | Timeout (`180s` `--lp=0`) |

**Key Methodological Conclusion**:
1. Native OPB eliminates the `115×–170×` CNF totalizer bloat and yields verified `VeriPB 3.0.2` UNSAT proofs where solver search terminates (`(7, 3)` in `0.023s`).
2. However, for $n \ge 10$ without orbit/symmetry elimination, raw truth-table PB/SAT solvers (even with SoPlex LP) are orders of magnitude slower than **Terwilliger LP/PSD + Graph-Tracked Recursive Restriction**, which certified `S_2 ≥ 85`, `Forced Antipode`, and `S_2 ≥ 86` on $n = 14$ in seconds!

---

## 5. Novelty, Limitations & Negative Results

- **Novelty Audit (`N3_CANDIDATE_ORIGINAL`)**: Checked `[Wei2026]` (`exusiaiwei/degree-sensitivity-lean`) source code and live public web/arXiv/Palomar status on 2026-12-10. Neither `forced_antipode_deg5_dim14`, `layer2_ge_85_deg5_dim14`, nor `S_2(f) ≥ 86` via Graph-Tracked Recursive Restriction appears in `[Wei2026]` or public literature; $B_5 \in \{13, 14\}$ remains open. As always, public search cannot guarantee absence of unpublished private work.
- **Honest Limitations & Unverified Items**:
  1. `S_2(f) ≥ 86` is currently **`M2_EXACT_CERTIFIED`** (zero-float `Fraction`), NOT yet `M4_KERNEL_VERIFIED` in Lean 4 (upgrading it to `lean-m4/` is a clear P0 Tier-3 task requiring ~25 small `BinoStep` certificates).
  2. The `134` surviving profiles (`401` `(profile, G_f)` pairs) in `S_2 ∈ {86..91}` remain open (`B_5 ∈ {13, 14}` is NOT yet resolved!).
  3. Top-1 PSD on the self-dual `S_2=86, S_3=194` profile hit HiGHS `status=4` (numerical difficulty) — strictly treated as **unverified/open**, NOT eliminated.
  4. `D=7 w=(3,2^4,1^5)` remains `M1_SOLVER_REPORTED` (Tier-1 HiGHS infeasible); `D=5 w=(2,1^{11})`, `D=8 w=(3,2^6,1^4)`, `D=8 w=(2^8,1^6)`, `D=12 w=(3^6,2^7)` remain open.

---

## 6. Recommended Tier-3 Priorities

1. **P0 — Upgrade `S_2(f) ≥ 86` to `M4_KERNEL_VERIFIED`** (export its 25 exact rational certificates into `lean-m4/` and pass `con-ron` + `nanoda` + `Lean`).
2. **P0 — Attack `S_2 = 86` (only 4 profiles, 78 `(profile, G_f)` pairs!) and `S_2 = 87..91` via Graph-Tracked `14 → 13 → 12 → 11` + Coupled $(f_0, f_1)$ LP + 13-var PSD + Edge-Split ($D_{ab} f$ degree $\le 3$!)**:
   - In `S_2 = 86`, `S_3=192, S_13=1` has ONLY **6 surviving defect graphs**! Check if `12 → 11` or `13-var PSD` or coupled `(f_0, f_1)` LP kills ALL 4 remaining `S_2 = 86` profiles (pushing to `S_2 ≥ 87` and further toward $B_5 = 13$!).
3. **P1 — Resolve `w = (2, 1^{11}), D = 5` definitively**: Use the Johnson-scheme harmonic vanishing $B^{(4)}(\Delta) = B^{(5)}(\Delta) = 0$ (since $\deg(\Delta) \le 3$) inside the coupled $(F_0, F_1)$ SDP on the unique `(S0, S1)` profile, AND/OR symmetry-broken PB (`VeriPB` symmetry rules) on layer 2 of $\Delta$ (28 edges on 11 vertices).
4. **P2 — Draft Initial Paper Skeleton**: Only once $S_2 \ge 86$ is `M4`-verified and the Tier-3 `S_2 = 86..91` push clarifies whether $B_5 = 13$ is within reach or whether a structural rigidity paper (`Forced Antipode + Graph-Tracked Restriction Cascade + Sharp S_2 Bounds`) is the right first publication unit.
