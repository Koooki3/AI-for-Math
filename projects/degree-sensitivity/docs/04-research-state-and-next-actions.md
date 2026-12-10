# Project A — DegreeSensitivity: Recoverable Research State & Next Actions

- **Last Updated**: 2026-12-10 (End of Tier-2)
- **Active Frontier**: $B_5 \in \{13, 14\}$ (Kushilevitz barrier $\alpha_0 = \log_3 6 \approx 1.63093$)
- **Privacy Status**: STRICTLY PRIVATE LOCAL REPOSITORY (no public push, no submission).

## 1. Verified Mathematical Results (Orthogonal `(E, M, N)` Ledger)

1. **`DegreeSensitivity.forced_antipode_deg5_dim14`** — **`(E3, M4_KERNEL_VERIFIED, N3_CANDIDATE_ORIGINAL)`**
   - Every normalized `(14, 5)` Boolean function satisfies $f(1^{14}) = \mathrm{true}$.
   - Verified end-to-end by **all 3 independent kernels** (`con-ron`: 15,786 declarations `--verified`; `nanoda`: accepted; `Lean default kernel`: accepted) via `projects/degree-sensitivity/lean-m4/scripts/verify-comparator.sh`.
   - Axioms: `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `native_decide`).
2. **`DegreeSensitivity.layer2_ge_85_deg5_dim14`** — **`(E3, M4_KERNEL_VERIFIED, N3_CANDIDATE_ORIGINAL)`**
   - Unconditionally $S_2(f) \ge 85$ (eliminates the unique $S_2 = 84$ integer profile; $|E_f| \le 6$, $\ge 2$ isolated vertices).
   - Verified end-to-end by all 3 independent kernels in `lean-m4/`.
3. **`S_2(f) ≥ 86` (Graph-Tracked `14 → 13 → 12` Recursive Restriction Double-Counting)** — **`(E3, M2_EXACT_CERTIFIED, N3_CANDIDATE_ORIGINAL)`**
   - Eliminates `S_2 = 85` completely with zero symmetry assumption (`G_f = 6K_2 ⊔ 2K_1` forced by $n_2 + n_3 = 0$, then $66 = 2 \cdot S_{11}(f_0^{(u)}) \le 13 \cdot 5 = 65$ contradiction).
   - Zero-float `fractions.Fraction` certificate: `projects/degree-sensitivity/outputs/s2-ge-86-m2-certificate.json`.
4. **Profile & Defect-Graph Reduction** (`240 → 150 → 134` profiles; `594 → 449 → 401` `(profile, G_f)` pairs):
   - Remaining branches: $S_2 \in \{86, 87, 88, 89, 90, 91\}$ (`4, 10, 18, 23, 36, 43` profiles respectively).
   - Full results: `work/tier2-defect-graph/graph_tracked_14_13_12_results.json`.
5. **Weighted Composition `D = 5` Collapse**:
   - 6/7 non-trivial $D = 5$ profiles eliminated with `M2` Farkas certificates (Tier-1).
   - Unique remaining profile `w = (2, 1^{11})` collapsed by coupled degree-3 derivative LP to a **single** integer `(S0, S1)` pair (`work/tier2-defect-graph/weighted_2_1_11_integer_audit.json`).
6. **Native OPB + RoundingSat 2 + VeriPB 3.0.2 Tooling Deployed on MLDA**:
   - Calibrated `M2` on `(7, 3)` UNSAT (`0.023s`, `VeriPB 3.0.2`: `s VERIFIED UNSATISFIABLE`) and `(9, 4)` SAT (`51.86s`, exact integer Möbius verified).

## 2. MLDA Remote Environment Map (`gpu51`, `wsl -- ssh mlda`)
- Lean 4 `v4.35.0-rc2` (`elan`, `lake`, `nanoda_bin`, `con-ron`): `~/zihao/cache/elan/bin`
- Verified `lean-m4/` project: `~/zihao/projects/ai-for-math/projects/degree-sensitivity/lean-m4`
- Native PB tools:
  - `RoundingSat 2` (with SoPlex 7.1.6): `~/zihao/tools/roundingsat/build/roundingsat`
  - `VeriPB 3.0.2` (Rust): `~/zihao/tools/VeriPB/target/release/veripb`
  - `drat-trim` / `lrat-check`: `~/zihao/tools/drat-trim/`
- Python envs: `~/zihao/venvs/pbsat` (`python-sat`, `highspy`, `scipy`, `sympy`), `~/zihao/envs/pb` (`Boost`, `GMP`, `Rust`, `CMake`).

## 3. Tier-3 Next Actions
1. **P0**: Export the 25 exact rational certificates of `S_2(f) ≥ 86` into `lean-m4/` and pass 3-kernel `verify-comparator.sh` (`M2 → M4`).
2. **P0**: Strengthen the Graph-Tracked Cascade (`14 → 13 → 12 → 11` + coupled `(f_0, f_1)` LP + 13-var PSD + edge-split degree-3 derivative $D_{ab} f$) targeting the 4 remaining `S_2 = 86` profiles and `S_2 = 87..91`.
3. **P1**: Resolve `w = (2, 1^{11}), D = 5` via harmonic vanishing $B^{(4)}(\Delta) = B^{(5)}(\Delta) = 0$ in coupled SDP or symmetry-broken VeriPB PB search on layer 2 of $\Delta$.
4. **P1**: Run coupled-derivative LP collapse on `D=8 w=(2^8, 1^6)` (`s=30`, breaks Kushilevitz!) and `D=8 w=(3, 2^6, 1^4)` (`s=28`, beats deg-8 record).
