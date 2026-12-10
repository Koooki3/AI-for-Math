# 专家项目意见登记表（AI Autonomous Mathematics Research）

- **登记日期**：2026-12-10
- **调研基准日期**：2026-12-10
- **项目定位**：独立 AI 驱动、形式化验证（Lean 4）、可复现的原创数学研究项目（而非简单的 Lean 自动定理证明项目）。
- **核心四项选题准入条件**：
  1. **Originality**：解决真实存在且尚无已知解答的数学问题。
  2. **Significance**：数学结果本身具有独立发表价值，而非依赖 AI 参与作为创新点。
  3. **Formalizability**：可通过 Lean 4 实现端到端形式化验证。
  4. **Tractability**：适合本地 AI agents 开展持续理论推导、反例搜索、计算探索与自主研究，不完全依赖大规模算力。

## 1. 六大候选问题登记与优先级

| 排名 | 候选问题 | 综合推荐指数 | 学术价值 | Lean 难度 | 算力需求 | 研究类型 | 立项定位 | 初始资源分配 |
|---|---|---:|---|---|---|---|---|---:|
| **1** | **Project A — DegreeSensitivity**（布尔函数敏感度–次数分离，突破 Kushilevitz 界 $\alpha_0=\log_3 6\approx 1.63093$） | **95/100** | 很高 | 中低 | 低至中 | 构造、理论 | **首选主线（首个推进题目）** | **45%** |
| **2** | **Project B — OptimalSignMatrices**（符号矩阵最优条件数渐近衰减指数 $\alpha_{\mathrm{opt}}\in [5/23, 1/2]$，Tao #23b） | **92/100** | 高 | 中高 | 低至中 | 矩阵分析、理论 | 推荐主线（第二顺位） | **30%** |
| **3** | **Project C — RankThreeDavenport**（$D(C_n^3)=3n-2$ 一般猜想与新零和恒等式，Tao #53a；排除 $n=15,20$） | **89/100** | 很高 | 中 | 中 | 组合数论 | 推荐主线（第三顺位） | **25%** |
| 4 | EFX 公平分配猜想（非负可加价值函数，并行推进存在性 $H_1$ 与反例 $H_2$） | 86/100 | 很高 | 中 | 中至高 | 算法、反例 | 备用议程 | 0% |
| 5 | 有理丢番图七元组（冻结非零有理数版本与正有理数版本，不得混用） | 83/100 | 高 | 低至中* | 中至高 | 数论、构造 | 备用议程 | 0% |
| 6 | Conway 99-Graph ($\operatorname{srg}(99,14,1,2)$，并行存在性与不存在性；高并发竞争风险) | 80/100 | 很高 | 低至中* | 高 | 图论、构造 | 备用议程 | 0% |

> `*` 验证具体构造相对容易，但证明不存在或建立一般性定理难度可能极高。

## 2. 对抗性选题排除记录（已排除误选目标）

| 审查对象 | 已确认障碍 / 既有成果 | 决策 |
|---|---|---|
| Leech Tree（18 顶点） | 2026-09-17 已有计算机辅助不存在性证明 | 排除该阶数 |
| Davenport $n=15, 20$ | 2026-11-15 论文（arXiv:2611.20197）及 Lean 4 项目已宣称解决 | 排除具体实例，仅保留一般猜想与未覆盖群族 |
| Sensitivity vs. Block Sensitivity | OpenAI 2026-09 已有超二次分离突破 | 排除，严禁与 Sensitivity vs. Degree 混淆 |
| EFX 一般单调 / 次模价值 | 已有反例 | 排除，仅保留非负可加价值情形 |
| Hadamard Matrix of Order 668 | 2026-08 已登记解决 | 排除 |
| 部分经典 Erdős 猜想 | OpenAI 2026-10 成果已覆盖且部分题库更新滞后（如 FrontierMath Erdős 最后人工更新 2026-10-29） | 暂不纳入，启动前须逐一核验 |

## 3. 对标高质量开源数学项目

- **传统数学家形式化标杆**：`teorth/pfr`（Blueprint、模块划分、CITATION.cff）、`leanprover-community/lean-liquid`、`leanprover-community/sphere-eversion`、`PatrickMassot/leanblueprint`。
- **AI 原创数学与验证标杆**：`openai/math`、`openai/ten-proofs`、`anthropics/formal-math`（Comparator + 外部 Kernel 检查 + CI）、`google-deepmind/formal-conjectures`、`epoch-research/LeanOpenProblems-results`。

## 4. 全流程数学正确性、质量门禁与署名/AI 披露规范

### 4.1 形式化与正确性硬门禁（`lake build` 成功 ≠ 数学解决）
1. 原始问题陈述与量词已冻结，论文定理与 Lean 定理语义严格一致。
2. 零 `sorry`、零 `admit`、零未披露自定义公理；使用 `#print axioms` 核验公理依赖，优先仅允许 `propext`、`Classical.choice`、`Quot.sound`。
3. 计算证书优先采用 Kernel 可验证机制；除非显式披露并提供独立验证，不依赖 `native_decide` 削弱信任边界。
4. 通过独立可信 `Challenge.lean` 的 Comparator 比对、外部 Kernel 验证与干净环境复现。
5. 完成退化情形、反例、隐含假设及实时原创性审查。

### 4.2 学术规范与 AI 披露（对齐 LMS 2026-12 与 SIAM 2026-05 政策）
- **AI 不作为作者**；人类署名基于实质贡献与责任承担。
- 在论文 `Methodology / AI Disclosure` 与 `evidence/ai-disclosure.md` 中如实披露 AI 在猜想、推导、构造搜索、证明、形式化及审查中的真实作用；绝不将 AI 审查冒充人类数学专家同行评审。
- 严格保留首次形成结果的时间戳、Git 提交链、负面结果与失败分析。
- **未经人工明确授权，绝不公开仓库、发布预印本或执行投稿。**
