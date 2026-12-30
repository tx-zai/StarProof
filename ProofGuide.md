# 从星形图到唯一阈值

这份导读说明机器证明如何接回原问题。各节附上相应的 Lean 文件，完整的量词和依赖以代码为准。

## 1　核对图和常数

设 $n\ge4$，$m=n-1$，中心值为 $c$，叶值为 $y_i$，全图均值为 $\mu=(c+\sum_i y_i)/n$。按 [Xiang–Zhao 第 3 页](https://arxiv.org/pdf/2611.31854v1#page=3) 的定义，分母对每条无向边的两个方向求和并除以二。Lean 的 `var_eq` 将其化为

$$
V_p=\left(\sum_i|y_i-c|^p\right)^{1/p}.
$$

分子是 $\left(|c-\mu|^p+\sum_i|y_i-\mu|^p\right)^{1/p}$。最佳常数取 $V_p>0$ 时比值的上确界。`graph_norm_max` 还证明这个上确界能取到。

主体证明在 $p$ 次幂下工作。由平移不变性可令中心值为零。在有限维单位球面上取到最大值。单叶试探值严格大于 1，因此非恒定极值的均值不能为零。利用非零倍缩放，可以再令均值为 1。此时 $\sum_i y_i=n$。

对应代码为 [Statement](StarProof/Statement.lean)、[Compact](StarProof/Compact.lean) 和 [Conjecture](StarProof/Conjecture.lean)。

## 2　为什么只有两种叶值

记 $q=p-1$，$\lambda=C_{S_n,p}^p$，$\phi(t)=|t|^{p-2}t$。对两个坐标作一增一减的扰动，得到共同的 $L$，满足

$$
\lambda\phi(y_i)-\phi(y_i-1)=L,\qquad nL=1-\sum_i\phi(y_i-1).
$$

由此排除 $[0,1]$ 内的叶值，并证明正负叶值都存在。在排除奇点后，对任意满足 $\sum_i h_i=0$ 的方向有

$$
\sum_i \delta_i h_i^2\ge0,\qquad
\delta_i=\lambda |y_i|^{p-2}-|y_i-1|^{p-2}.
$$

当 $p<2$ 时负叶值唯一，当 $p>2$ 时正叶值唯一，这两项由驻点函数的严格单调性得到。难点在另外一侧。

* 对 $1<p<2$，比较区间两端幂值之和与幂增量的比。若有两个不同正叶值，驻点方程迫使对应两坐标方向的二阶型严格为负。[Ratio](StarProof/Ratio.lean)、[Interval](StarProof/Interval.lean)、[TwoValues](StarProof/TwoValues.lean) 给出这个证明，也覆盖 $2<p<3$ 的两个负值问题。
* 对全部 $p>2$，令两个不同的负值为 $-b,-c$，$0<b<c$，记 $H_s=(1+s)^{q-1}$。两坐标二阶条件给出 $\delta_{-c}>0$，从而 $c>1$。需证的关键不等式为

$$
(b+c)H_bH_c<L(cH_c+bH_b).
$$

这里使用一个更短的实变量证明。取 $A=c(1+b)/(b(1+c))$、$B=(1+c)/(1+b)$，则 $A,B>1$ 且 $2A<AB+1$。定义 $g(t)=(t^q-t)/(t^q-1)$。在 $t>1$ 上，$g$ 严格递增而 $g(t)/(t+1)$ 严格递减。后者可从 $t^q-t^{-q}>q(t-t^{-1})$ 求得，该不等式也由一阶求导验证。

若 $B\le A$，直接用 $g$ 递增。若 $A<B$，用 $g(t)/(t+1)$ 递减及 $2A(B+1)<(AB+1)(A+1)$。两种情形都得到

$$
2A\,g(B)<(AB+1)g(A).
$$

[Secant](StarProof/Secant.lean) 和 [Roots](StarProof/Roots.lean) 完成单调性和代数换元。[Curvature](StarProof/Curvature.lean) 把结果化成二阶系数的不等式。[Perturb](StarProof/Perturb.lean) 使用所有正叶值构造零和方向。设 $P_i=\max(y_i,0)$、$H=\sum P_i$、$d=\delta_{-c}$。在正值坐标取方向 $P_i d$，在 $-c$ 处取 $L$，在 $-b$ 处取 $-(Hd+L)$，其余取零。利用 $H\ge b+c$ 和 $\delta_i y_i\le L$，二阶型严格为负，产生矛盾。

[AllGroups](StarProof/AllGroups.lean) 汇合上述结果。用计数确定正负组的大小关系，等分的边界由 [Equal](StarProof/Equal.lean) 单独排除。由此在所有目标指数上得到 `reduced_all`。

## 3　阈值由哪些曲线定义

令正组有 $u$ 片，取值 $Z+1$，负组有 $v$ 片，取值 $1-W$。此处 $Z>0$、$W>1$，$u+v=m$、$uZ-vW=1$。$u,v$ 可延拓为实权重，$k$ 始终取整数。若 $p<2$ 则 $u=k$，若 $p>2$ 则 $v=k$。固定分组的优化为

$$
\Lambda_k(n)=\max_{W>1}
 \frac{1+uZ^p+vW^p}{D},\qquad
D=u(Z+1)^p+v(W-1)^p.
$$

换元 $x=1/W$ 即得到 [README](README.md) 的闭区间延拓。对可行分组，两个端点的导数指向内部，最优值大于 1。[Branch](StarProof/Branch.lean) 和 [Envelope](StarProof/Envelope.lean) 给出存在性与连续性。[Level](StarProof/Level.lean) 验证实权重公式。`value_one` 在两个指数范围分别代入 $k=1$，对应[原猜想的两条公式](https://arxiv.org/pdf/2611.31854v1#page=38)。

## 4　为什么中间分组不能同时输给两端

固定 $n$ 和一个待比较的水平 $\lambda>1$，对 $d=1,-1$ 定义

$$
F_d(t)=t^p-\lambda(t+d)^p,\qquad
P_d(t)=\frac{mF_d(t)+1}{mt-d}.
$$

正侧取 $d=1,t=Z$，负侧取 $d=-1,t=W$。由均值约束有 $u(mZ-1)=v(mW+1)>0$，所以

$$
u(mZ-1)\left[P_1(Z)+P_{-1}(W)\right]
=m\left[1+uF_1(Z)+vF_{-1}(W)\right].
$$

右侧的符号恰好给出这一对叶值相对于 $\lambda$ 的胜负。现在两侧各自只依赖一个变量。令 $L_d(t)=\lambda(t+d)^{p-1}-t^{p-1}$，则 $F_d'=-pL_d$。导数 $P_d'$ 的符号由

$$
T_d(t)=-(mt-d)pL_d(t)-mF_d(t)-1
$$

决定。这里 $T_d(t)$ 是单变量辅助函数，和最终的分组阈值 $T_j(p)$ 分开使用。辅助函数从正值出发，一旦非正，此后严格为负。每条分组约束在坐标 $(mZ-1,mW+1)$ 中是一条射线。最优点还满足 $uT_1(Z)+vT_{-1}(W)=0$。

如果另一条射线有不低于当前最优值的点，[Ray](StarProof/Ray.lean) 将该点的一个坐标移到当前射线上，利用单调性推得当前两个导数的符号。来自相反方向的两条射线会强迫相反的严格符号，故

$$
\min(\Lambda_i,\Lambda_k)<\Lambda_j\quad (i<j<k).
$$

这个论证还确定了等高两组的 $Z,W$ 次序。详见 [Profiles](StarProof/Profiles.lean)、[Mode](StarProof/Mode.lean)、[Compare](StarProof/Compare.lean)、[Peak](StarProof/Peak.lean)。

## 5　交点存在和可微性

令 $\Delta_j(n)=\Lambda_j(n)-\Lambda_{j-1}(n)$。[Initial](StarProof/Initial.lean) 从整数图排除等分最优，再利用上节结论，得到 $\Delta_j(2j+1)<0$。

[Later](StarProof/Later.lean) 使用一个显式构造。选取 $c>0$ 使 $c^{p-1}<c$。在 $x=0$ 处求导可找到 $0<x<1$，使 $(c+x)^p+c(1-x)^p<c^p+c$。换元得一组 $Z=cW$ 和一个固定水平 $\lambda>1$。取 $u=t+1/Z$、$v=tc$，使 $uZ-vW=1$，令 $t$ 增大即可保持比值超过该水平。另一方面，[Tail](StarProof/Tail.lean) 证明固定分组在足够大的图上低于或等于该水平。射线比较从而给出某个 $n$ 满足 $\Delta_j(n)>0$。

[UniqueBranch](StarProof/UniqueBranch.lean) 证明固定分组的最优点唯一。如果有两个不同的内部最大点，两端驻点和中值定理给出的中间驻点会对应同一函数的三个零点。[Bend](StarProof/Bend.lean) 已证明该函数二阶导数处处非零，连续两次用罗尔定理即产生矛盾。

[ArgLimit](StarProof/ArgLimit.lean) 用紧性和唯一性证明最优参数连续。[MaxDerivative](StarProof/MaxDerivative.lean) 在最优点附近夹住最大值的差商，再由中值定理得出最大值导数。这里没有预设最优参数自身可微。

## 6　最后的符号问题

在等高的两组间，把 $\lambda$ 固定为共同最优值。用上一节的导数规则，[EnvelopeDerivative](StarProof/EnvelopeDerivative.lean) 得到

$$
\Lambda'_k(n)=
\begin{cases}
A_1(Z)/D,&p>2,\\
A_{-1}(W)/D,&1<p<2,
\end{cases}
\quad A_d(t)=F_d(t)+ptL_d(t).
$$

[Active](StarProof/Active.lean)、[Positive](StarProof/Positive.lean)、[Mass](StarProof/Mass.lean) 证明两个关键比值的单调性，并把分母拆成两项。[HighSlope](StarProof/HighSlope.lean) 完成 $p>2$ 的全部比较及小指数时第二个导数非负的比较。

当两个导数均负时，设 $B_i=A_{-1}(W_i)$，$L_i=L_1(Z_i)$，$r=(Z_1+1)/(Z_2+1)$，$q=p-1$，下标 1、2 依次对应分组 $j-1,j$。核心是同时控制负分子的变化和分母的比值。Lean 验证的估计包括

$$
\begin{aligned}
1-pL_1&\le q(1-q)(W_1-1)L_1,\\
q(1-q)L_2\log r&\le L_1-L_2,\\
pW_1(L_1-L_2)&\le B_2-B_1,\\
D_1/D_2&\le \min(r^p,9/2).
\end{aligned}
$$

[SmallIntercept](StarProof/SmallIntercept.lean)、[LogGain](StarProof/LogGain.lean)、[Denominator](StarProof/Denominator.lean) 分别给出这些估计。[Negative](StarProof/Negative.lean) 将其合并为 $B_1/D_1<B_2/D_2$。[Slope](StarProof/Slope.lean) 因而证明每一个内部零点都满足 $\Delta'_j>0$。

最后由 [Crossing](StarProof/Crossing.lean) 的唯一过零引理和 [Family](StarProof/Family.lean) 的分组次序定理，得到 [Complete](StarProof/Complete.lean) 中的全部阈值。这里不需要假设 $\Delta_j$ 在整个定义域严格递增。

## 7　怎样检查最终结论

[Audit.lean](Audit.lean) 按原文展开两个候选公式，并列出核心定理的公理依赖。[Replay.lean](Replay.lean) 在只导入外部依赖的环境中重新提交本项目的逻辑声明。两项检查分别回答了两个问题，即最终命题写了什么，以及证明能否被内核接受。

对于 $p=3$ 的具体整数值，[Small](StarProof/Small.lean) 用有理试点逐项覆盖 $n\le19$ 的竞争分组。[Large](StarProof/Large.lean) 令 $n=20+t^2$，对所有 $t\ge0$ 用判别式证明两叶组可以严格胜过任意单叶组。这个独立证明也覆盖没有上限的顶点数。

