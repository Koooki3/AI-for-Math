# AI for Math 本地自主科研范式与项目级 EI / RI 更新规范

- **生效日期**：2026-12-10
- **架构命名**：**Mathematical Research Infrastructure (MRI)**
- **上游基线**：
  - **EI**：`D:\codex\engineering-infrastructure\windows\runtime\engineering-workflow-kit\engineering-workflow\scripts\`（`ewk.py` SHA-256 `eea81538...`、`lifecycle.py` SHA-256 `c7a3502e...`）
  - **RI**：`d:\桌面\Research Infrastructure`（`Koooki3/Research-Infrastructure` `0.5.4.dev0` @ `fbb7dacff4a73696b0243026e285b15c5c67d189`，只读缓存于 `D:\codex\cache\ri-0.5.4`）
  - **Autoresearch**：`D:\codex\skills\autoresearch\SKILL.md`
  - **Playbook**：`D:\codex\docs\RESEARCH_BOOTSTRAP_PLAYBOOK.md`

## 1. 为什么通用 ML 科研栈不足以支撑原创数学研究（项目级范式升级）

原 `RESEARCH_BOOTSTRAP_PLAYBOOK.md` 面向 ML/Robotics 实验（统计显著性、GPU NFE 采样、随机种子复现）。原创数学研究具有根本不同的证据契约：

| 维度 | 通用 ML 科研（ConFlow 模式） | AI for Math 原创数学科研（MRI 模式） |
|---|---|---|
| **真理标准** | 统计估计量 + 随机种子配对检验（$p$-value / CI） | **精确零误差逻辑/算术证书**（整数/有理数精确验证 + Lean 4 Kernel 无 `sorry` 证明） |
| **反例与证伪** | 噪声环境下性能退化、机制反相关 | **单点精确反例或对偶不可行证书**（一个精确验证的见证即可推翻 31 年纪录；一个精确有理数 Farkas/LP/SDP 对偶即可证明上界 $B_d \le U$） |
| **搜索循环（Autoresearch）** | 修改 `train.py` 在 300s 内最小化 `val_bpb` | 在**冻结精确验证器**下，在固定时间/求解器预算内交替优化两类目标：<br>1. **Primal（构造）**：最大化敏感度 / 构造满足代数约束的见证；<br>2. **Dual（上界/阻滞）**：最小化有理数精确对偶目标以收紧理论界（如 $B_5 \le 14 \to 13$） |
| **信任分级** | `SCORE_REPLAY_VERIFIED` / `EXTERNAL_GPU_RECEIPT_UNAUTHENTICATED` | **三正交验证维度（`(E, M, N)`，`mri/governance.py`）**：<br>- **E（工程可复现性）**：`E0` 未验证 → `E1` 已记录 → `E2` 环境可复现 → `E3` `RI_SCORE_REPLAY_VERIFIED`；<br>- **M（数学正确性）**：`M0` 启发式 → `M1` 求解器报告（无独立证书） → `M2` 精确算术证书（纯整数/有理数零浮点核验） → `M3` 完整数学证明 → `M4` Lean 4 Kernel + Comparator (`nanoda`/`con-ron`) 验证；<br>- **N（原创性与学术意义）**：`N0` 未审查 → `N1` 已知结果复现 → `N2` 替代证明 → `N3` 候选原创 → `N4` 实时原创性审查通过。<br>**铁律**：`E3` 绝不自动升级 `M`；浮点 LP/SDP 或无独立证书的 MILP 不可行声明最高只标 `M1`。 |

## 2. 项目级 EI 更新（不污染全局 EI 核心）

1. **严格指令预算**：仓库根 `.ewk.json` 启用 `strict_instruction_inventory: true`、`max_instruction_bytes: 128`，`AGENTS.md` 保持精简，所有数学与工程硬约束下沉到 `mri/` 门禁与 `pytest` 测试。
2. **受保护路径**：`work/`、`.ri/` 与各子项目 `work/` 纳入 `protected_paths` 与 `.gitignore`，确保未发表证明草稿、原始求解器日志和 RI SQLite 账本不误提交。
3. **新增数学工程门禁**：
   - `mri/certificates.py`：任何宣称的见证（如 $(n, d)$ 布尔函数）或上界对偶（如精确有理数 LP/Terwilliger 证书）必须通过**独立、零浮点误差**的精确验证器；严禁接受浮点近似值（如 `1e-9` 容差）作为数学定理证据。
   - `mri/lean_gate.py`：静态与动态检查 Lean 4 项目（禁止 `sorry`/`admit`/`axiom`/`native_decide` 未披露绕过，核查 `Challenge.lean` 与主证明分离，核查 `#print axioms` 白名单）。
   - 所有代码修改须通过 `ruff check` + `pytest` + `ewk.py guard` 并记录 commit-bound 证据。

## 3. 项目级 RI 更新（遵循“不向 RI 核心硬编码领域逻辑”原则）

- **不修改** `d:\桌面\Research Infrastructure` 上游源码（严格遵守 `RESEARCH_BOOTSTRAP_PLAYBOOK.md` 第 4 节冻结条款）。
- 通过项目级桥接层 `mri/governance.py` 将数学研究生命周期接入 RI v0.5.4：
  1. **问题与假设注册**：每个数学子项目在 RI 账本中登记冻结的问题陈述哈希（`problem_statement_sha256`）、文献审计基线、竞争性假设图谱（Primal 存在性 vs. Dual 不存在性/障碍）与停机规则。
  2. **冻结度量契约（`MetricContract`）**：
     - Primal 构造指标：`sensitivity_at_degree_d`（`direction="max"`, 严格由精确整数 Möbius 变换核验 $\deg_{\mathbb{R}}(f) \le d$ 后才计有效分，否则返回失效哨兵并记 `FAIL/INVALID`）。
     - Dual 上界指标：`exact_dual_upper_bound`（`direction="min"`, 严格由精确 `fractions.Fraction` 对偶可行性核验后才计有效分，浮点解必须经过精确有理化并复算零违约）。
  3. **全量保留负面结果与失败分析**：被证伪的对称群族、失败的构造启发式、不可改进的 LP/SDP 松弛均作为正式 `Counterexample` / `EmpiricalProposition` 写入 RI 账本与项目日志，严禁删改或选择性报告。
  4. **外部计算回执（MLDA / ROSE / Colab）**：大型 SAT/MILP/SDP/Lean 验证在集群运行时，先冻结 `outputs/<stage>-preregistered-protocol.json` 并提交 Git，再执行集群计算，回传原始证书并由本地独立精确验证器复算升级至 `L1/L2/L3`。

## 4. 项目级 Autoresearch 适配（`mri/autoresearch_loop.py`）

- 沿用 `autoresearch` 5 列 TSV 契约：`commit\tmetric_value\tmemory_gb\tstatus\tdescription`（制表符分隔，`status ∈ {keep, discard, crash, proved}`），配套 JSONL 完整运行元数据（完整 SHA、冻结验证器哈希、求解器配置、超时、精确证书路径）。
- **不可妥协铁律**：
  - 评估器（`boolean_poly.py` / `certificates.py`）在实验循环期间**绝对冻结**。
  - 每轮迭代受显式时间预算与单轮超时约束；超时或验证失败记 `crash`/`discard`，绝不伪造分数。
  - 若局部启发式找到浮点/近似解，必须立刻通过精确整数/有理数验证器检验；未通过精确检验的候选一律记为无效，不得记为 `keep`。
