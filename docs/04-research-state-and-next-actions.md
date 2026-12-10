# AI for Math 可恢复研究状态与下一步行动（Tier-1 里程碑）

- **更新时间**：2026-12-10
- **当前主线**：**Project A — DegreeSensitivity**（按第三方专家审意见 100% 聚焦 Project A，暂不启动 B/C）
- **仓库状态**：本地 `main` 干净；未配置远程，严格私有（未经明确授权不推送/不公开/不投稿）。

---

## 1. Tier-1 已完成里程碑（全部绑定真实运行与证书证据）

1. **一手文献与竞争仓库源码级审计**：
   - 完成 `exusiaiwei/degree-sensitivity-lean`、`rexmhall09/c37-degree7-sensitivity22` (`verify22.py -> VALID`)、`DennisKoshta/c37-degree-sensitivity-certificate` 与 Tao #37a 逐文件审计，落盘 [`03-primary-source-audit-wei26-tao37a.md`](file:///d:/AI%20for%20Math/projects/degree-sensitivity/docs/03-primary-source-audit-wei26-tao37a.md)。
2. **MRI 治理升级与 Tier-0 勘误**：
   - 将单轴信任梯升级为三正交维度 `(E, M, N)`（`mri/governance.py`）；新增纯自然数 Kushilevitz 有理括号证书验证器与加权外层函数零浮点验证器（`mri/certificates.py`）；修复 `group_search.py` `res.status == 2` 状态码映射。
   - 保留历史 Tier-0 报告不覆盖，追加勘误表 [`01-tier0-audit-errata.md`](file:///d:/AI%20for%20Math/projects/degree-sensitivity/outputs/01-tier0-audit-errata.md)（重分类 $B_4=9$ 为 `N1/N2`，更新 $d=7$ 基线为 `22`，降级无证书 MILP 为 `M1_SOLVER_REPORTED`）。
3. **Lean 4 (`v4.35.0-rc2`) 部署与独立复现（MLDA）**：
   - 用户级安装 `elan 4.5.0` + `Lean 4.35.0-rc2` 于 MLDA `~/zihao/cache/elan`；
   - 独立复现 `exusiaiwei/degree-sensitivity-lean` 全量 `2805/2805` 构建并通过 `scripts/verify-comparator.sh`（`con-ron` + `nanoda` + `Lean default kernel` 三内核全部通过！）；
   - 构建并内核验证本项目 4 个纯 Lean 4 模块（`Challenge.lean`、`RationalBracket.lean`、`WeightedNoGo.lean`、`ForcedAntipodeGraph.lean`，9/9 jobs，零 `sorry`、零 `native_decide`、仅标准公理）。
4. **Tier-1 核心原创进展 — `(14, 5)` 强制对跖定理（Forced Antipode Theorem）**：
   - 证明任意正规化 `(14, 5)` 布尔函数必满足 $f(1^{14}) = 1$：
     - Steps 1A/1B/2A/2B/3 全部通过零浮点精确 `Fraction` + 5 整数 PSD 向量验证（`M2_EXACT_CERTIFIED`，见 [`forced-antipode-14-5-m2-certificate.json`](file:///d:/AI%20for%20Math/projects/degree-sensitivity/outputs/forced-antipode-14-5-m2-certificate.json)）；
     - Step 4 核心 13 顶点非正则图障碍 `no_trifree_2k2free_13_deg45` 已在 Lean 4 内核严格证毕（`M4_KERNEL_VERIFIED`，见 [`ForcedAntipodeGraph.lean`](file:///d:/AI%20for%20Math/projects/degree-sensitivity/lean/ForcedAntipodeGraph.lean)）。
5. **加权复合精确禁止定理与 MLDA 20 核四轨攻关**：
   - 精确筛查 4,342 个加权配置（含 1,742 个自递归 $\Phi_{\mathrm{Kush}} > 1$ 配置），并以精确 `Fraction` Farkas 认证（`M2`）证明了 $D=5$（6/6，确立 `w=(2,1^{11})` 为唯一非平凡 LP 可行加权配置）与 $D=6$（35/35）的完整 LP 禁止边界；
   - MLDA 20 核四轨 297 任务完成（`243.57s`，0 GPU），报告汇总于 [`02-tier1-findings-and-forced-antipode-report.md`](file:///d:/AI%20for%20Math/projects/degree-sensitivity/outputs/02-tier1-findings-and-forced-antipode-report.md)。

---

## 2. Tier-2 下一步高优先级路线

1. **端到端 Lean 4 形式化闭环（最高学术产出确定性）**：
   - 将 `(14, 5)` 强制对跖定理的 Steps 1–3（5 组有理/整数 PSD 证书）接入 Mathlib `TerwilligerPSD` / `RigidityMoments` + 已证毕的 `ForcedAntipodeGraph.no_trifree_2k2free_13_deg45`，实现单定理 `M4_KERNEL_VERIFIED` + `lake comparator`（`con-ron` + `nanoda`）验收。
2. **向 $B_5 = 13$ 精确极值定理推进（Route B 主线）**：
   - 在已证 $S_{14} = 1$ 的基础上，优先攻克边界分支 $S_2 = 85$（LP 已唯一钉死 $S_3 = 186, S_{13} = 0$！）与 $S_2 = 91$（$S_{14} = 1$）；探索 3 点关联矩与离散导数 $\partial_i f \in \{-1, 0, 1\}$（$\deg \le 4$）约束以消去剩余 $S_2 \in \{86..90\}$。
3. **定向 SAT/PB 攻关剩余 4 个未决加权突破目标（Route A/C）**：
   - 针对 MLDA MILP 超时的 4 个高价值目标（`D=8 m=11 (3,2^6,1^4)`、`D=5 m=12 (2,1^{11})`、`D=8 m=14 (2^8,1^6)`、`D=12 m=13 (3^6,2^7)`），引入 CaDiCaL/Kissat + 伪布尔编码或分支定界并导出可校验 DRAT/VIPR 证书。
