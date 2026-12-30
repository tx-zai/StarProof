# 星形图上的 Poincaré–Wirtinger 不等式与单叶公式的最优阈值

本项目以 Lean 4 形式化证明了 Xiang 与 Zhao 关于星形图最佳常数的[猜想 3.1](https://arxiv.org/pdf/2611.31854v1#page=38)，并确定了猜想中单叶公式成立的充要条件。对任意实数 $`1 \lt p \lt \infty`$ 且 $`p \ne 2`$，单叶公式恰在整数区间 $`4 \le n \le N(p)`$ 上成立。超过该区间后，单叶公式给出的值严格小于最佳常数。

**三次幂情形。** 当 $`p=3`$ 时，最优阈值为 $`N(3)=19`$。特别地，单叶公式在 19 个顶点的星形图上仍然成立，在 20 个顶点的星形图上首次失效。

[证明概要](ProofGuide.md) · [主定理](StarProof/Conjecture.lean) · [分支最优性定理](StarProof/Complete.lean) · [核验记录](verification.txt)

## 问题与记号

设 $`S_n`$ 为具有 $`n \ge 4`$ 个顶点的星形图，$`m=n-1`$ 为叶顶点数。设实值函数 $`f`$ 在中心顶点的值为 $`c`$，在各叶顶点的值为 $`y_1,\ldots,y_m`$。记全图均值为 $`\bar f`$，边变差为 $`V_p(f)`$。按[原文第 3 页](https://arxiv.org/pdf/2611.31854v1#page=3)的约定，

```math
\bar f=\frac{c+\sum_{i=1}^{m}y_i}{n},
\qquad V_p(f)=\left(\sum_{i=1}^{m}\lvert y_i-c\rvert^p\right)^{1/p}.
```

星形图的 Poincaré–Wirtinger 最佳常数为

```math
C_{S_n,p}=\sup_{V_p(f)\gt 0}\frac{\lVert f-\bar f\rVert_{\ell^p(S_n)}}{V_p(f)}.
```

最佳常数可由某个非常值函数取得。将极值函数平移并缩放，使中心值为零、全图均值为一。此时所有叶顶点按函数值分成两组，一组取相同的正值，另一组取相同的负值。以 $`k`$ 表示较小组的叶顶点数，称相应的单变量极值问题为第 $`k`$ 个分支。$`k=1`$ 时称为**单叶分支**。

## 分支极值与主定理

整数 $`k`$ 的可行条件为 $`1 \le k \lt m/2`$。记正、负叶值的重数分别为 $`u`$ 和 $`v`$，则

```math
(u,v)=
\begin{cases}
(k,m-k), & 1 \lt p \lt 2,\\
(m-k,k), & p \gt 2.
\end{cases}
```

固定 $`p`$，令 $`\Lambda_k(n)`$ 表示第 $`k`$ 个分支上范数比的 $`p`$ 次幂的最大值，即

```math
\Lambda_k(n)=\max_{0 \lt x \lt 1}\frac{(v+x)^p+u^{p-1}(v+x^p)}{(v+(u+1)x)^p+vu^{p-1}(1-x)^p}.
```

每个可行分支均在唯一的参数 $`x\in(0,1)`$ 处取得最大值。原猜想的两个公式分别对应上述两种重数配置下的 $`\Lambda_1(n)^{1/p}`$。

**定理 1（单叶公式的最优阈值）。** 对每个满足上述条件的指数 $`p`$，存在唯一整数 $`N(p)\ge 5`$，使得对所有整数 $`n\ge 4`$，

```math
\begin{aligned}
4 \le n \le N(p) &\quad\Longrightarrow\quad C_{S_n,p}=\Lambda_1(n)^{1/p},\\
n \gt N(p) &\quad\Longrightarrow\quad C_{S_n,p}\gt\Lambda_1(n)^{1/p}.
\end{aligned}
```

**定理 2（相邻分支的交点与最优区间）。** 将顶点数延拓为实参数 $`t`$，令 $`m=t-1`$，并将 $`u,v`$ 视为正实权重。定义 $`T_1(p)=4`$。对每个整数 $`j\ge 2`$，方程

```math
\Lambda_{j-1}(t)=\Lambda_j(t),\qquad t \gt 2j+1
```

恰有一个实根 $`T_j(p)`$。序列 $`T_j(p)`$ 严格递增并趋于正无穷。对整数 $`n\ge 4`$，第 $`j`$ 个分支可行且达到全局最优值，当且仅当

```math
T_j(p)\le n\le T_{j+1}(p).
```

若 $`T_j(p)`$ 为整数且 $`j\ge 2`$，则第 $`j-1`$ 与第 $`j`$ 个分支在该顶点数处同时最优。特别地，

```math
N(p)=\lfloor T_2(p)\rfloor .
```

## 形式化定理索引

项目入口为 [StarProof.lean](StarProof.lean)。下表中的声明均位于 `StarProof` 命名空间。

| 数学结论 | Lean 声明 | 源文件 |
| --- | --- | --- |
| 原猜想的范数表述及其逆命题 | `conjecture_3_1` | [Conjecture.lean](StarProof/Conjecture.lean) |
| 两类极值的可达性、最优阈值及阈值外的严格不等式 | `sharp_norm` | [Conjecture.lean](StarProof/Conjecture.lean) |
| 极值函数的两值结构与有限分支归约 | `Optimal.two_values_all`、`reduced_all` | [AllGroups.lean](StarProof/AllGroups.lean) |
| 分支最优参数与相邻交点的唯一性 | `unique_parameter`、`unique_crossing_all` | [Complete.lean](StarProof/Complete.lean) |
| 最优整数阈值的存在性与唯一性 | `exact_threshold` | [Complete.lean](StarProof/Complete.lean) |
| 全部分支的最优区间与阈值序列 | `sharp_threshold` | [Complete.lean](StarProof/Complete.lean) |
| 三次幂情形的精确阈值 | `Cubic.sharp_three` | [Sharp.lean](StarProof/Sharp.lean) |

[Statement.lean](StarProof/Statement.lean) 中的 `Valid` 表示对所有实值函数成立的幂次不等式，包含常值函数。`Best` 表示其最小可行系数 $`C_{S_n,p}^{\,p}`$。[Remaining.lean](StarProof/Remaining.lean) 将归约与分支比较所需的五项条件汇集为 `Remaining`。定理 `remaining_proved` 逐项证明这些条件，主定理无需附加分析假设。

## 构建与核验

依赖版本为 Lean 4.19.0 和 Mathlib v4.19.0。核验记录所用的 [Mathlib 提交](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b) 与 `lakefile.toml` 指定的版本对应。

### 标准 Lake 构建

安装 Git 和 elan 后，可在终端执行以下命令。

```sh
git clone https://github.com/tx-zai/StarProof.git
cd StarProof
lake update
lake exe cache get
lake build StarProof
lake env lean Audit.lean
lake env lean --run Replay.lean
```

### 基于本地缓存的 Windows 核验

仓库中的 [verification.txt](verification.txt) 由 [check.ps1](check.ps1) 生成。脚本要求工具目录包含 `lean-4.19.0-windows` 与已构建的 `mathlib`，默认路径为仓库上级目录中的 `.lean-tools`。在仓库根目录执行

```powershell
.\check.ps1
```

亦可通过 `-ToolsRoot` 指定工具目录。脚本在独立输出目录中重新编译项目，将警告视为错误，并记录各源文件的 SHA-256。现有日志对应此流程，未包含全新安装外部依赖的测试。

### 核验范围

- [Audit.lean](Audit.lean) 展开原猜想的两个候选公式，核对范数、边变差与上确界的定义，并列出 28 项定理的公理依赖。
- [Replay.lean](Replay.lean) 在仅载入外部依赖的环境中，将项目的逻辑声明重新提交给 Lean 内核。预编译的 Mathlib 不在逐项重放范围内。
- 一般阈值定理采用解析证明。三次幂的独立证明采用精确的多项式比较。两者均不依赖浮点求根或外部数值证书。

## 参考文献

Chenghao Xiang and Fayou Zhao. *[Sharp Poincaré-Wirtinger Inequalities on Finite Graphs](https://arxiv.org/abs/2611.31854v1)*. arXiv:2611.31854v1, Conjecture 3.1, p. 38.
