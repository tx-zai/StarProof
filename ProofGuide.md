# 星形图单叶公式的最优阈值及其形式化证明

[主定理与记号](README.md) · [形式化命题](StarProof/Conjecture.lean) · [一般阈值定理](StarProof/Complete.lean)

证明分为两个极值问题。首先固定顶点数，刻画所有极值函数的叶值结构，将图上的优化归约为有限个单变量分支的比较。随后将顶点数延拓为实参数，证明相邻分支恰有一个交点，并由交点的次序确定每个分支的最优区间。

全文设 $`1 \lt p \lt \infty`$ 且 $`p\ne 2`$，并记 $`q=p-1`$。分支指标始终取正整数。

## 1. 最佳常数的可达性与归一化

设星形图 $`S_n`$ 有 $`n\ge 4`$ 个顶点，$`m=n-1`$。函数 $`f`$ 在中心顶点的值为 $`c`$，在叶顶点的值为 $`y_i`$，全图均值为 $`\mu=(c+\sum_i y_i)/n`$。按 [Xiang 与 Zhao 的定义](https://arxiv.org/pdf/2611.31854v1#page=3)，边变差的 $`p`$ 次幂为沿每条边两个方向求和后的一半。由绝对值的对称性，

```math
V_p(f)^p=\frac{1}{2}\sum_{i=1}^{m}\left(\lvert y_i-c\rvert^p+\lvert c-y_i\rvert^p\right)
=\sum_{i=1}^{m}\lvert y_i-c\rvert^p.
```

因此，最佳常数的 $`p`$ 次幂满足

```math
C_{S_n,p}^{\,p}=\sup_{V_p(f)\gt 0}\frac{\lvert c-\mu\rvert^p+\sum_{i=1}^{m}\lvert y_i-\mu\rvert^p}{\sum_{i=1}^{m}\lvert y_i-c\rvert^p}.
```

由平移不变性可设 $`c=0`$。由齐次性可将优化限制在有限维叶值空间的单位球面 $`\max_i\lvert y_i\rvert=1`$ 上。该球面紧，且分母恒正，故连续的目标函数达到最大值。

单叶分支提供了目标值严格大于一的试探函数，而 $`\mu=0`$ 时目标值等于一。因此极值函数的均值非零。以 $`\mu^{-1}`$ 缩放后，中心值仍为零，均值为一，约束化为 $`\sum_i y_i=n`$。

**形式化依据**　[Statement.lean](StarProof/Statement.lean) 定义幂次不等式。[Compact.lean](StarProof/Compact.lean) 证明归一化极值函数的存在性。[Conjecture.lean](StarProof/Conjecture.lean) 中的 `var_eq` 与 `graph_norm_max` 分别给出边变差恒等式与范数比上确界的可达性。

## 2. 极值函数的两值结构

### 2.1 驻点方程与二阶必要条件

记 $`\lambda=C_{S_n,p}^{\,p}`$，并令 $`\phi(t)=\lvert t\rvert^{p-2}t`$，其中 $`\phi(0)=0`$。在均值约束下，函数

```math
1+\sum_{i=1}^m\left(\lvert y_i-1\rvert^p-\lambda\lvert y_i\rvert^p\right)
```

在极值点取得最大值零。对任意两个叶坐标施加大小相等、方向相反的扰动，得到与指标无关的常数 $`L`$，满足

```math
\lambda\phi(y_i)-\phi(y_i-1)=L,
\qquad nL=1-\sum_{i=1}^m\phi(y_i-1).
```

[Signs.lean](StarProof/Signs.lean) 证明，当 $`1\lt p\lt 2`$ 时 $`L\lt 1`$，当 $`p\gt 2`$ 时 $`L\gt\lambda`$。结合驻点方程可排除 $`[0,1]`$ 内的叶值，并证明两个区间 $`(-\infty,0)`$ 和 $`(1,\infty)`$ 中均有叶值。

在上述两个区间内，目标函数二次可微。对任意满足 $`\sum_i h_i=0`$ 的方向，二阶必要条件为

```math
\sum_{i=1}^{m}\delta(y_i)h_i^2\ge 0,
\qquad \delta(t)=\lambda\lvert t\rvert^{p-2}-\lvert t-1\rvert^{p-2}.
```

相应推导见 [Euler.lean](StarProof/Euler.lean) 与 [Variation.lean](StarProof/Variation.lean)。

### 2.2 同号叶值的唯一性

驻点方程左端的严格单调性给出两项结论。当 $`1\lt p\lt 2`$ 时，所有负叶值相等。当 $`p\gt 2`$ 时，所有正叶值相等。详见 [Uniqueness.lean](StarProof/Uniqueness.lean)。

对于 $`1\lt p\lt 2`$，若存在两个不同的正叶值，则幂函数增量的比较表明，与这两个坐标对应的二阶变分为负，违反二阶必要条件。该论证也适用于 $`2\lt p\lt 3`$ 时的负叶值。相关估计见 [Ratio.lean](StarProof/Ratio.lean)、[Interval.lean](StarProof/Interval.lean) 与 [TwoValues.lean](StarProof/TwoValues.lean)。

对任意 $`p\gt 2`$，反设存在两个不同的负叶值 $`-a,-b`$，其中 $`0\lt a\lt b`$。记 $`H_s=(1+s)^{q-1}`$。由驻点方程和 $`\delta(-a)+\delta(-b)\ge 0`$ 可得 $`\delta(-b)\gt 0`$ 及 $`b\gt 1`$。关键估计为

```math
(a+b)H_a H_b \lt L\bigl(bH_b+aH_a\bigr).
```

作代换

```math
A=\frac{b(1+a)}{a(1+b)},\qquad B=\frac{1+b}{1+a},\qquad
g(t)=\frac{t^q-t}{t^q-1}.
```

此时 $`A,B\gt 1`$ 且 $`2A\lt AB+1`$。在 $`t\gt 1`$ 上，$`g(t)`$ 严格递增，$`g(t)/(t+1)`$ 严格递减。后一性质由 $`t^q-t^{-q}\gt q(t-t^{-1})`$ 推出。若 $`B\le A`$，应用第一项单调性。若 $`A\lt B`$，则应用第二项单调性以及 $`2A(B+1)\lt(AB+1)(A+1)`$。两种情形均有

```math
2A g(B)\lt (AB+1)g(A).
```

[Secant.lean](StarProof/Secant.lean) 与 [Roots.lean](StarProof/Roots.lean) 据此证明关键估计。[Curvature.lean](StarProof/Curvature.lean) 将其转化为二阶变分系数的严格不等式。

令 $`P_i=\max(y_i,0)`$、$`H=\sum_iP_i`$、$`d=\delta(-b)`$。选定一对取值为 $`-a,-b`$ 的叶顶点，分别在这两个坐标上取扰动 $`-(Hd+L)`$ 和 $`L`$。在每个正坐标上取扰动 $`P_i d`$，其余坐标取零。该方向的分量之和为零。由 $`H\ge a+b`$ 及正坐标上的 $`\delta(y_i)y_i\le L`$，可推出二阶型严格为负，从而排除两个不同负叶值。具体构造见 [Perturb.lean](StarProof/Perturb.lean)。

### 2.3 重数约束

令 $`u,v`$ 分别为正、负叶值的重数。由 [Counts.lean](StarProof/Counts.lean)、[Direction.lean](StarProof/Direction.lean) 和 [Equal.lean](StarProof/Equal.lean) 可得

```math
u+v=m,\qquad
\begin{cases}
u\lt v, & 1\lt p\lt 2,\\
v\lt u, & p\gt 2.
\end{cases}
```

因而 $`k=\min(u,v)`$ 满足 $`1\le k\lt m/2`$。反之，每个可行分支的候选值均可由图上的实值函数实现。结合 [Realization.lean](StarProof/Realization.lean) 中的构造与 [AllGroups.lean](StarProof/AllGroups.lean) 中的 `reduced_all`，得到有限分支归约

```math
C_{S_n,p}^{\,p}=\max_{1\le k\lt m/2}\Lambda_k(n).
```

## 3. 分支的参数化与连续延拓

将顶点数延拓为实变量 $`t`$，记 $`m=t-1`$。对分支 $`k`$，当 $`1\lt p\lt 2`$ 时取 $`(u,v)=(k,m-k)`$，当 $`p\gt 2`$ 时取 $`(u,v)=(m-k,k)`$。以下将 $`u,v`$ 视为正实权重。设正、负叶值依次为 $`Z+1`$ 与 $`1-W`$，则

```math
Z\gt 0,\qquad W\gt 1,\qquad uZ-vW=1.
```

消去 $`Z=(1+vW)/u`$ 后，可行分支的极值问题化为

```math
\Lambda_k(t)=\max_{W\gt 1}\frac{1+uZ^p+vW^p}{D},
\qquad D=u(Z+1)^p+v(W-1)^p.
```

令 $`x=1/W`$，将分子与分母同乘 $`u^{p-1}x^p`$，即得 [主定理中的分支公式](README.md)。在 $`x=0`$ 处商为一。对 $`t\gt 2k+1`$，商在零处的导数为正，在一处的导数为负，故最大值严格大于一并在开区间内取得。

为处理等分边界 $`t=2k+1`$，在闭区间 $`0\le x\le 1`$ 上取上确界。这一延拓与可行域内的最大值一致，且 $`\Lambda_k`$ 在 $`[2k+1,\infty)`$ 上连续。令 $`k=1`$ 即得[猜想 3.1 的两个候选公式](https://arxiv.org/pdf/2611.31854v1#page=38)。

相关证明见 [Branch.lean](StarProof/Branch.lean)、[Envelope.lean](StarProof/Envelope.lean) 与 [Level.lean](StarProof/Level.lean)。

## 4. 分支指标的严格拟凹性

固定 $`t`$ 及比较水平 $`\lambda\gt 1`$。对 $`d\in\{1,-1\}`$ 定义

```math
F_d(s)=s^p-\lambda(s+d)^p,\qquad
P_d(s)=\frac{mF_d(s)+1}{ms-d}.
```

正叶值对应 $`(d,s)=(1,Z)`$，负叶值对应 $`(d,s)=(-1,W)`$。由均值约束可得 $`u(mZ-1)=v(mW+1)\gt 0`$，进而有

```math
u(mZ-1)\bigl(P_1(Z)+P_{-1}(W)\bigr)
=m\bigl(1+uF_1(Z)+vF_{-1}(W)\bigr).
```

右端等于分支商与 $`\lambda`$ 之差的 $`mD`$ 倍。因此，只需判定两个单变量函数之和的符号。令

```math
\begin{aligned}
L_d(s)&=\lambda(s+d)^{p-1}-s^{p-1},\\
Q_d(s)&=-p(ms-d)L_d(s)-mF_d(s)-1.
\end{aligned}
```

直接求导得 $`P_d'(s)=mQ_d(s)/(ms-d)^2`$。在相应定义域内，若 $`Q_d`$ 在某点非正，则在该点右侧严格为负。取 $`\lambda`$ 为当前分支的最大值时，最优点还满足 $`uQ_1(Z)+vQ_{-1}(W)=0`$。定义与单调性证明见 [Profiles.lean](StarProof/Profiles.lean) 和 [Mode.lean](StarProof/Mode.lean)，其中 $`Q_d`$ 对应 `sideT`。

每一对权重在坐标 $`(mZ-1,mW+1)`$ 下确定一条射线。设另一分支的目标值达到或超过当前最大值。沿坐标方向将该分支的对应点投影到当前射线上，应用上述单调性。若另一分支的负叶权重较大，则 $`Q_1(Z)\gt 0`$ 且 $`Q_{-1}(W)\lt 0`$。若该权重较小，则两项的符号均反向。两组严格不等式不能同时成立，故对任意三个可行指标 $`i\lt j\lt k`$，

```math
\Lambda_j(t)\gt\min\{\Lambda_i(t),\Lambda_k(t)\}.
```

这也确定了最优值相等时两分支的参数次序。在相同的 $`t`$ 下，负叶权重 $`v`$ 较大的分支对应较大的 $`Z`$ 与较小的 $`W`$。详见 [Ray.lean](StarProof/Ray.lean)、[Compare.lean](StarProof/Compare.lean) 和 [Peak.lean](StarProof/Peak.lean)。

## 5. 相邻分支交点的存在性

对整数 $`j\ge 2`$，定义连续差函数 $`\Delta_j(t)=\Lambda_j(t)-\Lambda_{j-1}(t)`$，其中 $`t\ge 2j+1`$。

**左端点处的严格负性。** 当 $`t=2j+1`$ 时，第 $`j`$ 个分支对应等重数配置。第 2 节排除了此配置成为全局极值的可能性。结合延伸至等分边界的严格拟凹性，可得 $`\Delta_j(2j+1)\lt 0`$。详见 [Initial.lean](StarProof/Initial.lean)。

**正值点的构造。** 选取 $`a\gt 0`$ 使 $`a^{p-1}\lt a`$。函数 $`x\mapsto(a+x)^p+a(1-x)^p`$ 在零处的导数为负，故存在 $`0\lt x\lt 1`$ 使

```math
(a+x)^p+a(1-x)^p\lt a^p+a.
```

取 $`W=1/x`$ 及 $`Z=aW`$。上式保证存在固定的 $`\lambda\gt 1`$，使 $`F_1(Z)+aF_{-1}(W)\gt 0`$。对参数 $`s\gt 0`$ 令 $`u=s+1/Z`$、$`v=sa`$，则恒有 $`uZ-vW=1`$。当 $`s`$ 充分大时，这两个权重均超过 $`j`$，相应的商严格大于 $`\lambda`$。

另一方面，固定指标 $`j-1`$ 后，充分大的 $`t`$ 满足 $`\Lambda_{j-1}(t)\le\lambda`$。第 $`j`$ 个分支的射线介于该固定分支与上述构造的射线之间。由第 4 节的比较可得某个 $`t\gt 2j+1`$ 满足 $`\Delta_j(t)\gt 0`$。介值定理遂保证交点存在。详见 [Tail.lean](StarProof/Tail.lean) 与 [Later.lean](StarProof/Later.lean)。

## 6. 最优参数的唯一性与分支求导

固定可行分支，取 $`\lambda=\Lambda_k(t)`$。沿均值约束令

```math
G(W)=1+uF_1\left(\frac{1+vW}{u}\right)+vF_{-1}(W).
```

若存在两个不同的内部最大点，则 $`G`$ 在两点均取零且导数为零。由罗尔定理，$`G'`$ 在两点之间另有一个零点。令 $`x=1/W`$，将 $`G'(W)`$ 除以 $`pvW^{p-1}`$，得到

```math
B(x)=1+\left(\frac{v+x}{u}\right)^q
-\lambda\left(\frac{v+(u+1)x}{u}\right)^q
-\lambda(1-x)^q.
```

[Bend.lean](StarProof/Bend.lean) 证明 $`B''(x)`$ 在 $`(0,1)`$ 内处处非零。若 $`B`$ 有三个不同的零点，连续两次应用罗尔定理即得矛盾。因此各分支的最优参数唯一，见 [UniqueBranch.lean](StarProof/UniqueBranch.lean)。

[ArgLimit.lean](StarProof/ArgLimit.lean) 由紧性与唯一性证明最优参数连续。[MaxDerivative.lean](StarProof/MaxDerivative.lean) 分别固定相邻两点处的最优参数，对最优值的差商给出上下界，并由中值定理得到包络求导公式。此论证仅要求最优参数连续，无需假设它可微。

令 $`A_d(s)=F_d(s)+psL_d(s)`$。在相应最优点处，[EnvelopeDerivative.lean](StarProof/EnvelopeDerivative.lean) 给出

```math
\Lambda_k'(t)=
\begin{cases}
A_{-1}(W)/D, & 1\lt p\lt 2,\\
A_1(Z)/D, & p\gt 2.
\end{cases}
```

## 7. 交点处的导数比较与阈值唯一性

设 $`\Delta_j(t)=0`$ 且 $`t\gt 2j+1`$。以下用下标 $`1,2`$ 分别表示分支 $`j-1,j`$，并固定共同的最优值 $`\lambda`$。目标是证明

```math
\Delta_j'(t)=\Lambda_j'(t)-\Lambda_{j-1}'(t)\gt 0.
```

[Active.lean](StarProof/Active.lean)、[Positive.lean](StarProof/Positive.lean) 和 [Mass.lean](StarProof/Mass.lean) 建立比值单调性与分母分解公式。[HighSlope.lean](StarProof/HighSlope.lean) 由此处理 $`p\gt 2`$ 的情形，以及 $`1\lt p\lt 2`$ 且 $`\Lambda_j'(t)\ge 0`$ 的情形。

### 7.1 两个分支导数均为负的情形

设 $`1\lt p\lt 2`$ 且 $`\Lambda_j'(t)\lt 0`$。为区别于带符号的函数 $`L_d`$，记 $`\ell_i=L_1(Z_i)`$。另记

```math
B_i=A_{-1}(W_i),\qquad r=\frac{Z_1+1}{Z_2+1},\qquad \rho=\frac{D_1}{D_2}.
```

由参数次序与单调性得 $`r\gt 1`$、$`0\lt\ell_2\lt\ell_1`$ 及 $`B_1\lt B_2\lt 0`$。对分子和分母分别有

```math
\begin{aligned}
-m B_2 &\lt 1-p\ell_2,\\
1-p\ell_1 &\le q(1-q)(W_1-1)\ell_1,\\
q(1-q)\ell_2\log r &\le \ell_1-\ell_2,\\
pW_1(\ell_1-\ell_2) &\le B_2-B_1,\\
\rho &\le \min\{r^p,9/2\}.
\end{aligned}
```

所需的导数比较 $`B_1/D_1\lt B_2/D_2`$ 等价于 $`-B_2(\rho-1)\lt B_2-B_1`$。若 $`\rho\le 1`$，左端非正而右端为正。若 $`\rho\gt 1`$，则应用

```math
\rho-1\le\frac{27}{8}\log\rho\le\frac{27}{8}p\log r,
\qquad q(1-q)\le\frac{7}{40}p
```

以及 $`m\ge 4`$，得到

```math
4(-B_2)(\rho-1)\lt (1-p\ell_2)(\rho-1)\le 4(B_2-B_1).
```

这就证明了两个负导数的严格次序。相应估计见 [SmallIntercept.lean](StarProof/SmallIntercept.lean)、[LogGain.lean](StarProof/LogGain.lean)、[Denominator.lean](StarProof/Denominator.lean) 与 [Negative.lean](StarProof/Negative.lean)。

### 7.2 交点唯一性与最优分支分类

[Slope.lean](StarProof/Slope.lean) 中的 `rises_all` 证明每个内部零点的导数均为正。由连续性与第 5 节的符号条件，差函数恰有一个零点 $`T_j(p)`$，且在该点左侧为负、右侧为正。这一步只需要零点处的导数信息，见 [Crossing.lean](StarProof/Crossing.lean)。

取 $`T_1(p)=4`$。若某个 $`j\ge 2`$ 满足 $`T_{j+1}(p)\le T_j(p)`$，则在 $`t=T_j(p)`$ 处有

```math
\Lambda_{j-1}(t)=\Lambda_j(t)\le\Lambda_{j+1}(t),
```

与第 4 节的严格拟凹性矛盾。因此阈值序列严格递增。又因 $`T_j(p)\gt 2j+1`$ 对所有 $`j\ge 2`$ 成立，故 $`T_j(p)`$ 趋于正无穷。

依次比较相邻分支可知，第 $`j`$ 个分支可行并达到全局最优值的充要条件为 $`T_j(p)\le n\le T_{j+1}(p)`$。取 $`j=1`$，得到

```math
N(p)=\lfloor T_2(p)\rfloor,\qquad
C_{S_n,p}=\Lambda_1(n)^{1/p}\iff 4\le n\le N(p)
```

其中 $`n`$ 为不小于四的整数。若 $`n\gt N(p)`$，则单叶分支严格次优。相关定理见 [Family.lean](StarProof/Family.lean)、[Complete.lean](StarProof/Complete.lean) 与 [Conjecture.lean](StarProof/Conjecture.lean)。

## 8. 三次幂情形的独立证明

当 $`p=3`$ 时，可用多项式判别式直接确定整数阈值。记 $`b=W-1`$，令 $`R(n,k,b)`$ 为具有 $`k`$ 个取值为 $`-b`$ 的叶顶点且其余叶值相等的归一化配置所对应的范数比的三次幂。其显式表达式见 [Cubic.lean](StarProof/Cubic.lean)。

- 对 $`4\le n\le 19`$，[Small.lean](StarProof/Small.lean) 以有理参数 $`19/3`$ 验证全部 56 对可行的 $`(n,k)`$，其中 $`k\ge 2`$。对每一对指标及任意 $`b\ge 0`$，均有 $`R(n,k,b)\lt R(n,1,19/3)`$。
- 对 $`n\ge 20`$，[Large.lean](StarProof/Large.lean) 代入 $`n=20+s^2`$，利用多项式系数的正性证明，对任意 $`s\ge 0`$ 及 $`b\ge 0`$，均有 $`R(n,1,b)\lt R(n,2,s+5)`$。

结合 [Threshold.lean](StarProof/Threshold.lean) 的变量代换与 [Sharp.lean](StarProof/Sharp.lean) 的范数幂次表述，得到 $`N(3)=19`$。

## 9. 形式化命题与内核核验

[Audit.lean](Audit.lean) 按原文展开两个候选公式，通过 Lean 的定义相等性核对展开式与 `conjecture_3_1` 的类型，并输出主要定理的公理依赖。[Replay.lean](Replay.lean) 以外部依赖构成初始环境，逐项重放本项目编译后的逻辑声明。

[核验记录](verification.txt) 包含工具链版本、源文件哈希、公理依赖和内核重放结果。构建命令及外部依赖范围见 [README](README.md)。
