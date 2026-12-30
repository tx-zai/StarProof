# 星形图单叶公式的最优阈值 · Lean 4 证明

**对每个实数 $1<p<\infty$ 且 $p\ne2$，存在唯一的整数 $N(p)\ge5$，使单叶公式对整数 $n\ge4$ 成立当且仅当 $n\le N(p)$。** 超过阈值后，单叶候选最大值严格偏小。阈值由一个唯一的实数交点决定。三次幂的独立证明给出 $N(3)=19$。

研究对象为 Chenghao Xiang、Fayou Zhao 在 [Sharp Poincaré-Wirtinger Inequalities on Finite Graphs 第 38 页猜想 3.1](https://arxiv.org/pdf/2611.31854v1#page=38) 中给出的两个单变量公式。这个项目证明了其成立范围的充要条件。

## 从哪里开始读

| 关注的问题 | 代码入口 |
|---|---|
| 是否与论文的范数、边变差、上确界和两个候选公式一致 | [Conjecture.lean](StarProof/Conjecture.lean) 的 `conjecture_3_1` 与 [Audit.lean](Audit.lean) 的展开式 |
| 阈值如何确定，越界后是否有严格差距 | [Conjecture.lean](StarProof/Conjecture.lean) 的 `sharp_norm` |
| 每组在何时最优，等高时如何处理 | [Complete.lean](StarProof/Complete.lean) 的 `sharp_threshold` |
| 只看不带论文假设的全指数结论 | [Complete.lean](StarProof/Complete.lean) 的 `all_exponents`、`exact_threshold` |
| 上一版留下的五项前提是否全部消除 | [Complete.lean](StarProof/Complete.lean) 的 `remaining_proved` |
| $p=3$ 的具体分界 | [Sharp.lean](StarProof/Sharp.lean) 的 `Cubic.sharp_three` |
| 证明方法与模块之间的联系 | [中文证明导读](ProofGuide.md) |
| 本地编译、源码哈希、公理清单和内核复查 | [verification.txt](verification.txt) |

所有定理都在 `StarProof` 命名空间内。项目入口为 [StarProof.lean](StarProof.lean)。`Remaining` 是为审计保留的旧版命题集合。新版构造了它的证明，也直接经 `reduced_all` 和 `shape_all` 证明全指数结论。主定理没有要求调用者提供分组、单峰性、导数、数值证书等假设。

## 精确命题

令 $m=n-1$，$1\le k<m/2$。当 $1<p<2$ 时令 $(u,v)=(k,m-k)$，当 $p>2$ 时令 $(u,v)=(m-k,k)$。定义

$$
\Lambda_k(n)=\max_{0<x<1}
\frac{(v+x)^p+u^{p-1}(v+x^p)}
     {(v+(u+1)x)^p+vu^{p-1}(1-x)^p}.
$$

对可行分组，最大值在开区间内取得且最优参数唯一。代码将这个定义延拓到闭区间上取上确界，以便在等分边界使用。原公式即 $\Lambda_1(n)^{1/p}$。

对每个整数 $j\ge2$，方程 $\Lambda_{j-1}(t)=\Lambda_j(t)$ 在 $t>2j+1$ 恰有一个实根 $T_j(p)$。令 $T_1=4$。这些阈值严格递增且趋于无穷。对每个整数 $n\ge4$，第 $j$ 组可行并达到最佳系数，当且仅当 $T_j\le n\le T_{j+1}$。因此

$$
N(p)=\lfloor T_2(p)\rfloor,\qquad
C_{S_n,p}=\Lambda_1(n)^{1/p}
\quad\Longleftrightarrow\quad 4\le n\le N(p)
\quad(n\ge4).
$$

定理使用的 $C_{S_n,p}$ 完全按[原文第 3 页](https://arxiv.org/pdf/2611.31854v1#page=3)取值。它遍历任意中心值和全部实数叶值，要求边变差严格为正。等价的幂次不等式 `Valid` 还覆盖常值函数。`Best` 表示最小可行幂次系数 $C_{S_n,p}^{\,p}$。

## 如何复查

本机核验采用 Lean 4.19.0 和 Mathlib v4.19.0，Mathlib 提交号 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。在原工作区的 PowerShell 中执行

```powershell
Set-Location D:\math\StarProof
.\check.ps1
```

[check.ps1](check.ps1) 每次使用新的输出目录，逐一编译项目文件和 [Audit.lean](Audit.lean)，把编译警告视作错误，检查公理报告并执行 [Replay.lean](Replay.lean)。它依赖上级目录下的 `.lean-tools` 本地工具链和外部库缓存。项目压缩包只包含源码、构建配置、核验程序、说明和日志。

其他装有 Git 与 elan 的机器可以解压后进入含 `lakefile.toml` 的目录，按以下标准 Lake 流程获取依赖并复核

```sh
lake update
lake exe cache get
lake build StarProof
lake env lean Audit.lean
lake env lean --run Replay.lean
```

本次实际运行了本机缓存方式。其他机器从网络全新安装依赖的流程未在本机模拟。

## 核验范围

核验涉及原猜想、最佳整数阈值与严格越界、各分组唯一最优参数、相邻交点唯一性与次序、所有分组最优区间以及 $p=3$ 的具体阈值。一般证明没有调用数值求根、Python 程序或外部求解器。内核复查以相应版本的外部库为基础，重放项目的逻辑声明。预编译的 Mathlib 本身未逐条重放。

证明采用了若干与中文稿不同的解析论证。原稿中额外的渐近展开、隐式方程的所有等价表述以及附录多组小数区间没有在此项目逐项验证。形式化结果的范围以最终定理和定义为准。它不涉及研究优先权、同行评审或发表状态的判断。

