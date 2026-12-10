# Project A — DegreeSensitivity: Tier-4 Research Delivery Report

- **Date**: 2026-12-10
- **Stage**: Tier-4 Complete (`M4` Unconditional Self-Dualization Reduction + `M2` Complete $S_2 = 89$ & $E_{14}$ Anomaly-Covering Certifications)
- **Privacy Status**: Strictly Private Local Repository — NO public push, NO remote sync, NO submission.

---

## 1. Executive Summary (`E, M, N` Orthogonal Evidence Table)

| Deliverable / Result | Engineering (`E`) | Math Validity (`M`) | Novelty (`N`) | Verification Evidence |
| --- | --- | --- | --- | --- |
| **Self-Contained Kasami–Tokura Low-Weight Dichotomy** (`0 < wt(h) < 7/4 * 2^{n-r}`) | `E3` | **`M4_KERNEL_VERIFIED`** | `N1_KNOWN_FORMALIZED` (elementary coordinate-free Lean 4 proof) | `KasamiTokuraRM.lean`, 3 kernels, 3 standard axioms |
| **Unconditional $S_{13}(f) \le 1$** (`P21` + `P19` eliminated end-to-end) | `E3` | **`M4_KERNEL_VERIFIED`** | `N2_CANDIDATE_ORIGINAL` (P19 outline from 3rd-party review, independently audited & formalized) | `P19P21CosetRigidity.lean` + `KasamiTokuraRM.lean`, 3 kernels |
| **Unconditional Full Self-Dualization Reduction** ($\exists(14,5)\,f \Rightarrow \exists$ pointwise self-dual $(14,5)\,F$) | `E3` | **`M4_KERNEL_VERIFIED`** | `N2_CANDIDATE_ORIGINAL` (end-to-end premise-free Lean 4 chain; Towell attributed for self-dualization step) | `Challenge.lean` / `Solution.lean` (`8/8` theorems, `con-ron` 17,116 decls + `nanoda` + Lean 4) |
| **Self-Dual Local Incidence & 2-Adic Homology** ($V_i, U_i, D_{ij}, \partial_4 C = 0 \pmod 2$) | `E3` | **`M4_KERNEL_VERIFIED`** | `N2_CANDIDATE_ORIGINAL` | `SelfDualHomology.lean`, 3 standard axioms |
| **Exact 7 Closed 2-Manifold Link Classification** (6 triangulated 2-spheres + $K_6 \sqcup K_6$) | `E3` | **`M3_PROVED`** | `N2_CANDIDATE_ORIGINAL` | Proof in `paper/main.tex` §5 + exhaustive check in `test_tier4_p19_and_homology.py` |
| **$E_{14}$ ($S_2 = 91$) Anomaly-Covering Theorem** (no anomaly-free coordinate exists on $E_{14}$) | `E3` | **`M2_CERTIFIED`** | `N2_CANDIDATE_ORIGINAL` | **14 / 14 `s VERIFIED UNSATISFIABLE`** (VeriPB 3.0.2, 57s on MLDA, SHA-256 archived) |
| **Complete Elimination of $S_2 = 89$** ($\implies S_2(f) \ge 90$: $P_3$ [189] + $2K_2$ A [337] + $2K_2$ B [150]) | `E3` | **`M2_CERTIFIED`** | `N2_CANDIDATE_ORIGINAL` | **676 / 676 `s VERIFIED UNSATISFIABLE`** (VeriPB 3.0.2 on MLDA, 0 timeouts, SHA-256 archived) |
| **Higher-Degree Weighted Composition Screen** ($D = 6, 7, 8$ exact integer block-symmetrized check) | `E3` | `M1_EXACT_NECESSARY` | `N0_OPEN_HYPOTHESIS` | `audit_tier4_p1_weighted_d678.py`: 6/6 integer-profile feasible (`D=8, w=(2^9,1^2)` $m=11$ live) |
| **$B_5 = 13$ / Kushilevitz Barrier** | — | **OPEN** | — | Only 2 self-dual branches remain: $S_2 = 90$ ($K_2$) and $S_2 = 91$ ($E_{14}$) |

---

## 2. Major Mathematical Milestones Achieved in Tier-4

### 2.1 Zero-Premise Lean 4 Formalization of Full Self-Dualization (`M4_KERNEL_VERIFIED`)
We closed the final Tier-3 gap (`P19` and `P21` + external Kasami–Tokura dependency) by writing three new Lean 4 modules (~4,550 lines total, zero `sorry`, zero `native_decide`, zero custom axioms):
1. **`DegreeSensitivity/SelfDualHomology.lean`** (468 lines): Proves exact 2-adic divisibility $\sum_{T \supseteq U} z_T = (-1)^{|U|+1} 2^{5-|U|} c_U \equiv 0 \pmod{2^{5-|U|}}$, the quintic $\mathbb{F}_2$-cycle boundary condition $\partial_4 C = 0 \pmod 2$, $R = 28 - 12e$, $V_i = 36 + 4\delta_i + p_i$, $U_i = -20 - 4\delta_i - 2p_i$, and $D_{ij} = 8 + 8 \cdot \mathbf{1}_{\{i,j\}\in E_f}$.
2. **`DegreeSensitivity/P19P21CosetRigidity.lean`** (~1,970 lines): Formalizes both the 8-edge simple-graph degree obstruction killing `P21` ($E_{\mathrm{even}} = 16, R_{\mathrm{even}} = 0$) and the complete 2-dimensional Fourier coset rigidity proof killing `P19` ($0 \in H$ for $k = 0, 1, 2$ and $0 \notin H$ Types A & B).
3. **`DegreeSensitivity/KasamiTokuraRM.lean`** (~2,115 lines): A completely self-contained, elementary, coordinate-free proof of the Kasami–Tokura (1970) low-weight dichotomy for all $0 < \mathrm{wt}(h) < \frac{7}{4} \cdot 2^{n-r}$, bridging `evenPartInt f` into $\mathrm{RM}(4, 14)$ and proving `layer13_le_one_deg5_dim14` and `full_self_dual_reduction_deg5_dim14` unconditionally.

All **8 advertised theorems** in `lean-m4/Challenge.lean` and `Solution.lean` passed 3-kernel verification on MLDA (`mlda_3kernel_8theorems.log`):
- `#print axioms` on all 8 advertised + 7 internal theorems: strictly `[propext, Classical.choice, Quot.sound]`.
- `con-ron`: accepted 17,116 declarations (`--verified`) — `con-ron kernel accepts the solution`.
- `nanoda`: `nanoda kernel accepts the solution`.
- Lean default kernel (`v4.35.0-rc2`): `Lean default kernel accepts the solution` — `Your solution is okay!`.

### 2.2 Exact 7 Closed 2-Manifold Link Classification & 690 / 690 VeriPB Certificates (`M2_CERTIFIED`)
In any anomaly-free isolated coordinate derivative ($i$ with $\delta_i = 0$) of a self-dual $(14, 5)$ candidate with triangle-free defect graph ($|E_f| \le 2$):
- The $\mathbb{F}_2$-cycle condition $\partial_4 C = 0 \pmod 2$ plus non-defect pair bound $d_{uv} \le 5$ forces **$d_{\{a,b,c\}} \in \{0, 2\}$ for all 286 triples**.
- Every isolated vertex $j \in V_i$ has active link $\mathcal{L}_j$ forming a closed simplicial 2-manifold with all vertex degrees in $\{4, 5\}$ and $\chi(\mathcal{L}_j) = +2$ — classified exhaustively into **exactly 7 closed 2-manifolds**: 6 connected triangulated 2-spheres ($v \in \{6, 7, 8, 9, 10, 12\}$; $v=11$ impossible) plus the unique disconnected $\mathbb{R}P^2 \sqcup \mathbb{R}P^2$ hemicosahedron union **$K_6 \sqcup K_6$** ($v=12, \chi = 1+1 = +2$).

Deploying `RoundingSat` + `VeriPB 3.0.2` on MLDA yielded **690 / 690 `s VERIFIED UNSATISFIABLE`** (0 timeouts, 0 errors; all 690 SHA-256 proof hashes archived):
1. **$E_{14}$ ($S_2 = 91$) Anomaly-Covering Theorem**: `14 / 14` (`7 links × p_i ∈ {1, 2}`, 57s) $\implies$ no anomaly-free coordinate exists on $E_{14}$.
2. **$S_2 = 89, P_3$ Complete Elimination**: `189 / 189` exact orbits across all 7 links (2m 54s).
3. **$S_2 = 89, 2K_2$ Case A ($\delta_i = 0$)**: `337 / 337` exact orbits across all 7 links.
4. **$S_2 = 89, 2K_2$ Case B ($\delta_i = 1$, defect-vertex derivative)**: Proved the 2-line exact identity $2\sum_{u \ne w^*} t_{u, w^*} = \deg_B(w^*) \le 12$, guaranteeing $\ge 4$ isolated vertices with $t_{u, w^*} = 0$, again forcing $\mathcal{L}_0$ into the exact same 7 closed 2-manifolds (`150` orbits):
   - `126 / 150` certified `UNSAT` directly;
   - `24 / 150` returned spurious `SAT` derivative assignments violating ternary Booleanity $\Delta_{d_1}h(1_S) \in \{-1, 0, 1\}$ at Hamming weight 5 ($16\Delta_{d_1}h \in \{-32, -48\}$);
   - Adding the exact 35-variable sparse weight-5 Möbius ternary bounds for all $\binom{13}{5} = 1,287$ 5-sets (verified 1,287/1,287 against FWHT with 0 mismatches) certified all **`24 / 24` `s VERIFIED UNSATISFIABLE`** in 1m 27s!

Combined with our `M4` automatic self-duality theorem at $S_2 = 89$, this **completely eliminates $S_2 = 89$** (`S_2(f) >= 90`, `M2_CERTIFIED`), leaving ONLY two self-dual branches in the entire $(14, 5)$ problem: **$S_2 = 90$ ($K_2$, $R = 16$)** and **$S_2 = 91$ ($E_{14}$, $R = 28$)**.

---

## 3. Explicit Verification Boundaries & Open Risks
1. **Semantic Encoding Gap for `M2_CERTIFIED` Results**: While all 690 `.pbp` proofs were independently checked by `VeriPB 3.0.2`, the equivalence between the mathematical Boolean-function problem, the 7-manifold orbit enumeration, and the Python-generated `.opb` encodings is verified by unit tests and direct FWHT cross-checks, NOT yet formalized in Lean 4.
2. **LaTeX PDF Compilation**: `paper/main.tex` and `paper/references.bib` have been updated with all Tier-4 theorems and verified DOIs (`ElffersNordstrom2018`, `BogaertsGochtMcCreeshNordstrom2023`), but no TeX engine (`pdflatex`/`xelatex`/`tectonic`) is currently installed on local Windows/WSL2/MLDA, so PDF compilation remains unverified.
3. **Novelty & Peer Review**: External human peer review has not been performed; Towell's concurrent repository (`queelius/boolean-degree-sensitivity`) remains properly credited and audited.
