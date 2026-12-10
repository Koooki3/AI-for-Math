# AI for Math 研究议程与竞争性假设图谱

- **更新日期**：2026-12-10
- **当前执行主线**：**Project A — DegreeSensitivity**（首个问题，45% 初始资源；建立 AI for Math 本地研究范式并验证端到端闭环）

## 1. 组合研究议程（动态资源分配）

| 项目代号 | 核心目标 | 实时新颖性审计状态（2026-12-10） | 优先级与分配 | 状态 |
|---|---|---|---|---|
| **A. DegreeSensitivity** | 突破布尔函数敏感度–实次数 Kushilevitz 指数 $\alpha_0=\log_3 6\approx 1.63093$，或精确决定低次极值 $B_5, B_6$ 并推进非均匀加权复合/高阶上界理论 | **已于 2026-12-10 完成一手源码审计**（详见 `projects/degree-sensitivity/docs/03-primary-source-audit-wei26-tao37a.md`）：`[Wei2026]` 证明 $B_2=3, B_3=6, B_4=9$，给出 $(13,5)$ 加权复合见证（9-bit `outerG9`），并证明 $B_5\le 14, B_6\le 20, B_7\le 28, B_8\le 36, B_9\le 46$；`[R2026]`（Tao #37a）给出 $(22, 7)$ 加权复合见证（8-bit `G`）。**当前主攻缺口**：$B_5\in\{13,14\}$（$14$ 破 Kushilevitz；证明 $B_5=13$ 亦为完整纯数学定理）、$B_6\in\{18,19,20\}$、$B_7\in[22,28]$、$B_8\in[27,36]$、$B_9\in[36,46]$ 及一般加权复合指数 $\alpha_{\mathrm{wc}}(F)$。 | **P0（当前 100% 聚焦，暂不启动 B/C）** | `IN_PROGRESS (Tier-1)` |
| **B. OptimalSignMatrices** | 改进符号矩阵条件数衰减指数 $\alpha_{\mathrm{opt}}\in[5/23, 1/2]$ 或普适构造 | 待启动前做逐页文献审计（arXiv:2511.14653 + Tao #23b 2026 更新） | P1 (30%) | `PLANNED` |
| **C. RankThreeDavenport** | $D(C_n^3)=3n-2$ 一般猜想/未覆盖合数群族与新 signed incidence identities | 已知排除 $n=15,20$（arXiv:2611.20197）；待启动前做逐页审计 | P2 (25%) | `PLANNED` |
| D–F. 备用（EFX / Diophantine-7 / Conway-99） | 动态储备，待主线受阻或新工具出现时评估 | 初步登记完成 | Standby (0%) | `PLANNED` |

---

## 2. Project A（DegreeSensitivity）核心瓶颈定位与竞争性假设图谱

经 2026-12-10 实时文献审计，原有“仅盲目搜索任意低次函数”的思路存在重大盲区：
1. **$d=4$ 已完全关闭**：Wei (2026-11) 已证明 $B_4 = 9$（$\log_4 9 \approx 1.585 < \log_3 6$），无需在 $d=4$ 浪费任何搜索算力。
2. **$d=5$ 处于刀锋决断点（$B_5 \in \{13, 14\}$）**：
   - 若存在 $(n=14, d=5)$ 布尔函数，则 $\frac{\log 14}{\log 5} \approx 1.6397385 > \frac{\log 6}{\log 3} \approx 1.6309298$，**直接打破 31 年的 Kushilevitz 界**！
   - 若不存在，则 **$B_5 = 13$ 为精确极值**，直接闭合 $d=5$ 开放缺口（将 Wei 2026-11 的 $B_5 \le 14$ 严格推进到紧界 $B_5 = 13$）！
3. **$d=6$ 存在明确突破窗口（$B_6 \in \{18, 19, 20\}$）**：
   - 已知复合下界 $B_6 \ge B_2 B_3 = 18$；只要找到 $(19, 6)$（指数 $1.6433$）或 $(20, 6)$（指数 $1.6719$）即破 Kushilevitz 界；反之若能将上界从 $20$ 压到 $19$ 甚至 $18$，同样是严格超越 2026-11 最优界的新数学定理！
4. **$d \ge 7$ 与对称群轨道压缩空间**：
   - Kushilevitz $(6, 3)$ 本质上是 $PSL(2,5)\cong A_5$ 2-传递群不变函数（仅少数轨道变量）；
   - 更高阶 $d \in \{5, 6, 7, 8, 9, \dots\}$ 下，利用**群不变轨道压缩（$G \le S_n$）**、**块对称/复合扰动**、**双层/三层组合设计（Steiner / Paley / 射影平面 / 循环群 / 圈积）**可将 $2^n$ 搜索空间压缩数个数量级，系统探索超越 Kushilevitz 的显式构造。

### 竞争性假设图谱（Competing Hypotheses）

```mermaid
flowchart TD
    Q["Core Question: What is max sensitivity B_d at degree d, and can s(f) > deg(f)^(log_3 6)?"]
    Q --> H1["H1 (Primal d=5): Exists f on n=14, deg<=5, s=14 (Breaks Kushilevitz: 1.6397)"]
    Q --> H2["H2 (Dual d=5): B_5 = 13 is sharp (No (14,5) exists; provable via stronger Terwilliger/SOS/subgraph/exact SAT-MILP obstruction)"]
    Q --> H3["H3 (Primal d=6,7,8,9): Exists group-invariant or structured (n,d) beating log_3 6 (e.g. (19,6), (20,6), (24,7), (30,8), (37,9))"]
    Q --> H4["H4 (Dual d>=6): Higher-order Terwilliger / flag-algebra / local-profile LP-SDP strictly tightens B_6<=20, B_7<=28, B_8<=36, B_9<=46 or asymptotic constant"]
    Q --> H5["H5 (Asymptotic / Composition): Non-trivial composition / gadget modification beyond standard f o g improves asymptotic exponent or small-d lower bounds (e.g. B_7, B_8)"]
    H1 -.->|"Mutually Exclusive"| H2
```

### 显式停机与转向规则（Stop / Pivot Rules）

1. **H1 vs H2 决断规则**：
   - 若发现任意精确验证的 $(n, d)$ 见证满足 $\frac{\log n}{\log d} > \frac{\log 6}{\log 3}$：立即冻结证据、独立多路径验证、推导复合定理、构建 Lean 4 形式化与论文草稿，并触发**重大科研突破人工汇报**。
   - 若在 $d=5$ 上通过理论分析 + 对偶优化 / 精确剪枝证明了 $B_5 = 13$（无浮点误差、独立有理/整数证书或无分支遗漏的穷举证书可复核）：同样作为**实质性原创数学成果**（闭合 $B_5$ 精确值），推进 Lean 4 形式化与更高 $d=6,7,8$ 推广。
   - 若 $d=5$ 对称/结构化搜索全军覆没且高阶对偶松弛稳定停留在 $14.0$（无法低于 $14$，也无法排除 $(14,5)$）：立刻记录精确松弛瓶颈与失败分析，按证据动态调整预算转向 $d=6,7$ 构造搜索（H3/H5）与更强结构不等式（H4），避免盲目烧算力。
2. **资源升级规则**：
   - Tier-0（本地 20 核 Windows CPU）：精确代数引擎、已知见证验证、对称化/Terwilliger 精确 LP/对偶复现与加强、中小规模群不变 MILP/SAT 扫描。
   - Tier-1（MLDA `gpu51` 64 核 / 251 GiB RAM）：大规模群不变/半对称/分块 MILP/SAT/C++ 分支定界与高阶 SDP/LP 对偶求解（按预注册协议执行）。
   - Formalization（Lean 4）：在获得实质原创定理/见证/上界证书后，需要安装 Lean 4（`elan`）或由人工确认安装授权后执行端到端 `lake build` + Comparator 验证（当前本机与 MLDA 均未预装 `elan/lean`，已如实登记为工具缺口）。
