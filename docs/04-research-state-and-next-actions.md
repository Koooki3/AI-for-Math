# AI for Math 可恢复研究状态与下一步行动计划

- **最后更新**：2026-12-10
- **当前分支 / 提交基线**：`main`（工作区 `d:\AI for Math`，纯私有本地仓库，无公开 remote）
- **当前阶段**：Project A (`DegreeSensitivity`) **Tier-0 闭环完成**（基础设施落地 + 文献/算力审计 + 精确验证/对偶/群搜索/GPU RRR/增量扩张首轮完成 + RI v0.5.4 `SCORE_REPLAY_VERIFIED` 通过），准备进入 **Tier-1（MLDA 64 核集群 + 高阶对偶/构造突破）**。

## 1. 已验证完成的里程碑

1. **专家项目意见登记完成**：[`docs/00-expert-proposal-registry.md`](00-expert-proposal-registry.md)（6 题优先级、对抗排除清单、45/30/25 分配、LMS/SIAM AI 披露规则）。
2. **AI for Math 本地研究范式（MRI）与项目级 EI/RI 更新完成**：
   - EI：`.ewk.json`（严格指令清单 `<=128B`）、`AGENTS.md`、`ewk.py guard`、`ruff`、`pytest` 全通过。
   - RI：固定 `Koooki3/Research-Infrastructure` `0.5.4.dev0` @ `fbb7dacf` 只读运行于 `.ri/runtime`，不改动上游源码；`projects/degree-sensitivity/experiments/run_tier0_ri_study.py` 导出并验证通过 DB-free **`SCORE_REPLAY_VERIFIED`**。
   - Autoresearch：`mri/autoresearch_loop.py` 5 列 `results.tsv` + JSONL 伴随日志就位。
   - MRI 数学门禁：`mri/certificates.py`（纯整数 Möbius + 纯 `Fraction` Farkas）与 `mri/lean_gate.py` 就位。
3. **Project A (`DegreeSensitivity`) Tier-0 科学产物就位**：
   - 详见 [`projects/degree-sensitivity/outputs/01-tier0-audit-and-evidence-report.md`](../projects/degree-sensitivity/outputs/01-tier0-audit-and-evidence-report.md)。
   - 已冻结 Tier-1 MLDA 预注册协议：[`projects/degree-sensitivity/outputs/tier1-mlda-preregistered-protocol.json`](../projects/degree-sensitivity/outputs/tier1-mlda-preregistered-protocol.json)。

## 2. 竞争性假设最新状态（2026-12-10）

| 假设 | 状态 | 最新证据 |
|---|---|---|
| **H1** ($d=5$: 存在 $(14,5)$ 破 Kushilevitz) | `OPEN (NARROWED)` | 35+ 高对称/圈积/多块/几何群（含 `PSL(2,13)`, `Heawood(336)`, `RhombicDodec Oh`）已精确证明不可行；2 种 $(12,5)$ 经典复合不可扩张至 13；待查中低对称群（`C14, D14, O`）与无对称束搜索。 |
| **H2** ($d=4,5$: 精确上界 $B_4=9$, 瞄准 $B_5=13$) | `PARTIALLY_SUPPORTED` | 已独立完成 8 行精确证明 $B_4=9$（`L2` 验证）；已证实单纯 2-点 Terwilliger SDP 在 $(10,4),(15,5)$ 上可行，攻克 $(15,5)\to(14,5)$ 需耦合 3-点/子立方体/整除性或禁用子图障碍。 |
| **H3** ($d\ge 6$: 对称/块结构破 Kushilevitz) | `OPEN (NARROWED)` | 60+ 高对称/圈积/多块族在 $(19,6),(20,6),(24,7),(25,7),(30,8),(37,9)$ 被精确证明不可行；待在 MLDA 上完结 `Z19xZ6`, `Johnson J(6,3) S6/A6`, `Dodecahedron I_h` 及非独立对角块结构。 |
| **H4** ($d\ge 6$: 更紧上界 $B_6\le 19$ 等) | `OPEN` | 已完成一元精确 Farkas 证书直至 $d=9$；已修复 HiGHS presolve 假不可行陷阱；下一步构建无误判纯有理数 3-点/局部子立方体对偶。 |
| **H5** (非平凡复合与 $B_7, B_8$ 下界) | `PARTIALLY_SUPPORTED` | 已构建 $(21,7)$ 非三角形代入见证；下一步结合已知 $(13,5)$ 精确结构探索 $d=7,8$ 新下界。 |

## 3. 阻塞与需人工决策项（Human-in-the-Loop Gate）

1. **Lean 4 (`elan` / `lake`) 安装授权（`L3` 形式化阻塞）**：
   - 现状：本机 Windows、WSL2（`Ubuntu-26.04`）与 MLDA（`gpu51`）均未安装 `elan`/`lean`/`lake`。
   - 需求：如需推进 `L3: LEAN4_KERNEL_VERIFIED` 端到端 `lake build` 与 Comparator 验证，请确认是否授权在 WSL2（或 MLDA）中安装 `elan` 及 Mathlib 缓存（放到 `D:` 或 MLDA `/usr1`）。
2. **Tier-1 MLDA 64 核集群计算启动确认**：
   - 预注册协议 `tier1-mlda-preregistered-protocol.json` 已就绪，MLDA `gpu51` 实测 64 核 / 243 GiB RAM / 4×A5000 全空闲。下一轮可直接同步代码并在 MLDA 上并行跑：
     - `T1-A`：64 核并发无对称增量扩张束搜索（$d=5: 10\to 11\to 12\to 13\to 14$）+ $(13,5)$ 见证结构逆向；
     - `T1-B`：完结 8 个本机超时中对称 MILP 群（`C13, D14, C14, Z19xZ6, Johnson J(6,3)` 等）；
     - `T1-C`：构建针对 $(15,5)$ 与 $(14,5)$ 的精确 3-点/子立方体/整除性障碍证明器。
3. **参考文献原仓库核验**：
   - 建议允许拉取/阅读 `exusiaiwei/degree-sensitivity-lean` 的公开源码，精确核对 $(13,5)$ 见证结构及 $B_5\le 14, B_6\le 20$ 的确切 Terwilliger 证明细节，以避免重复劳动并直接在其前沿之上突破。
