# 计算资源与形式化工具链实测审计（2026-12-10）

> 遵守严格资源优先级：**1. MLDA (`gpu51`) > 2. Google Colab > 3. ROSE Cluster 02（仅免费 `rose` QoS）> 4. 本机 Windows / WSL2**。

## 1. 本机 Windows（当前工作区 `d:\AI for Math`）

- **硬件**：20 逻辑 CPU，无本机 PyTorch CUDA（`torch.cuda.is_available() == False`）。
- **已验证工具**：
  - `python`：`C:\anaconda\python.exe`（Python 3.12.8）
  - `git`：`C:\Git\cmd\git.exe`
  - Python 数学/工程库：`numpy`、`scipy 1.18.0`（内置 HiGHS 精确 LP/MILP 求解器 `scipy.optimize.linprog` / `milp`）、`sympy 1.14.0`、`numba 0.65.1`（CPU JIT 加速）、`pycosat 0.6.6`（PicoSAT）、`torch 2.13.0`、`pytest 9.0.3`、`ruff 0.15.1`、`mypy 1.20.2`。
  - EI 脚本：`D:\codex\engineering-infrastructure\windows\runtime\engineering-workflow-kit\engineering-workflow\scripts\ewk.py`（沙箱内实测可执行）。
  - RI 源码：`d:\桌面\Research Infrastructure`（`0.5.4.dev0` @ `3104d95c`；注：Windows AppContainer 沙箱内默认无法直接读 `d:\桌面`，运行 RI 账本脚本时需通过 `RI_ROOT` 指向可访问位置或在授权环境下运行）。
- **缺失项**：`lean`、`lake`、`elan`、`z3`、`pysat`、`ortools`、`cvxpy`、`gcc/cl` 均未在 Windows 宿主机安装。

## 2. 本机 WSL2（`Ubuntu-26.04`）

- **已验证工具**：`/usr/bin/python3`、`/home/kooki3/.local/bin/uv`、`/usr/bin/gcc`、`/usr/bin/g++`、`~/.ssh/config`（已配置 `mlda`/`gpu51` 与 `rose`/`10.97.216.128` 别名）。
- **缺失项**：`lean`、`lake`、`elan`、`z3`、`kissat`、`cadical` 未安装（`~/.elan/bin` 不存在）。

## 3. 授权集群 Priority 1：MLDA（`gpu51` via `wsl -- ssh mlda`）

- **2026-12-10 实测状态（只读探测通过）**：
  - 主机名：`gpu51`
  - CPU：**64 核**
  - 内存：**251 GiB 总量 / 243 GiB 可用**
  - GPU：**4 × NVIDIA RTX A5000 (24 GiB)**，实测全部 `0%` 空闲
  - 工具：`/usr/bin/gcc`、`/usr/bin/g++`、`/usr/bin/python3`（另有 `~/miniforge3/envs/torch`、`~/miniforge3/envs/ocbench`）
- **缺失项**：`lean`、`lake`、`elan` 未安装。
- **使用纪律**：所有集群重计算任务须先在本地 Git 提交预注册协议（`outputs/<stage>-preregistered-protocol.json`），带明确超时与预算上限，回传结果后经本地独立精确验证器复核。

## 4. 授权集群 Priority 2 & 3

- **Google Colab**：授权个人账号，作为独立复现与 GPU 辅助备选。
- **ROSE Cluster 02 (`10.97.216.128`)**：**严格仅限免费 `rose` QoS**，严禁动用付费队列或干扰已有任务；本阶段尚未探测（按需启用，当前 MLDA 64 核已充分富裕）。

## 5. 工具缺口与阻塞边界记录

| 缺口 | 影响阶段 | 当前应对策略 | 升级条件 |
|---|---|---|---|
| **未安装 Lean 4 (`elan`/`lake`)** | `L3: LEAN4_KERNEL_VERIFIED` 端到端编译与 Comparator 核验 | 1. 本地先完成 `L1/L2` 精确整数/有理数证书与 RI `SCORE_REPLAY_VERIFIED` 闭环；<br>2. 同步产出语法规范的 Lean 4 源码框架与静态门禁检查；<br>3. 实际需要 `lake build` 编译验证时请求用户授权安装 `elan`（WSL2 或 MLDA）。 | 获得实质原创见证或严格新上界证书准备进入 `L3` 阶段时 |
| **未安装 `pysat`/`z3`/`cvxpy`** | 大规模 CNF SAT / SDP 求解 | 本地已有 `scipy.optimize.milp` (HiGHS)、`pycosat`、`sympy`、`numba`；WSL2/MLDA 有 `gcc/g++` 可编译高性能专用搜索器或按需在受控环境中检查已有求解器。 | 当 HiGHS/pycosat/C++ 专用引擎成为实质瓶颈时 |
