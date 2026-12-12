# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lonigro–Chruściński conjecture on phase-modified Fourier measurements in time-dependent two-classical dephasing

## Original statement

    Let $r_j$ be the diagonal entries of the initial system state in the dephasing basis. For a bath density operator, write $\sigma=\sum_{n\ge 0}q_n|b_n\rangle\langle b_n|$, where the nonnegative weights sum to one and $b_n$ has norm one whenever $q_n>0$. Such a representation exists for every bath density operator, including on an infinite-dimensional bath.
    
    Let $U_j(s)=\exp(-isH_j)$ be the unitary group of the bath Hamiltonian in the dephasing sector indexed by $j$. The joint propagator over an interval of duration $s$ is $\sum_j E_j\otimes U_j(s)$. The following formulas are the one- and two-time joint Lüders probabilities of equation (2) for the diagonal initial system state. The bath propagates from its post-measurement state between interventions.
    
    $$
    \begin{aligned}
    p_1(x)&=\sum_j r_j |V_{jx}|^2,\\
    p_2(y,t_2;x,t_1)
    &=\sum_j r_j|V_{jx}|^2\sum_{n\ge 0}q_n
    \left\|\sum_k \overline{V_{ky}}V_{kx}
     U_k(t_2-t_1)U_j(t_1-t_0)b_n\right\|^2 .
    \end{aligned}
    $$
    
    Assume two-classicality. For all $t_0\le t_1\le t_2$, the single-time probabilities are normalized and the two-time probabilities have both single-time marginals.
    
    $$
    \sum_x p_1(x)=1,\qquad
    \sum_x p_2(y,t_2;x,t_1)=p_1(y),\qquad
    \sum_y p_2(y,t_2;x,t_1)=p_1(x).
    $$
    
    Assume genuine time dependence. For some fixed outcomes $x,y$, the two-time probabilities differ between two ordered pairs of measurement times at or after $t_0$.
    
    Must the measurement projectors come from the phase-modified Fourier family in equation (32), up to relabeling the measurement outcomes? Equivalently, must there exist unit-modulus complex numbers $a_j$ and $c_x$, and a permutation $s$ of the outcomes, such that
    
    $$
    V_{jx}=\frac{a_j c_x}{\sqrt d}
     \exp\!\left(\frac{2\pi\mathrm i\,j\,s(x)}{d}\right)
     \qquad (0\le j,x<d)?
    $$
    
    Here the factors $a_j$ are the phases on the dephasing coordinates in equation (32), and the column phases $c_x$ leave the measurement projectors unchanged.

## Source or original work

    Davide Lonigro and Dariusz Chruściński, On the classicality of quantum dephasing processes, arXiv:2211.02014v2. The conjecture is on page eleven in Section Three dot Two, immediately after the proof of Proposition Three dot Three. It refers to the phase-modified Fourier measurement family in Equation Thirty-two on page nine. Section One, page two, allows an infinite-dimensional bath.

## Definitions and assumptions

    Let the system have dimension $d\ge1$ with dephasing basis $(e_j)_{j=0}^{d-1}$ and projectors $E_j=|e_j\rangle\langle e_j|$. The bath is a complex Hilbert space, possibly infinite-dimensional. For each $j$, let $H_j$ be a time-independent self-adjoint bath Hamiltonian. The initial joint state at a real time $t_0$ is the product $\rho\otimes\sigma$ of a system density matrix and a bath density operator. Assume the system state $\rho$ is diagonal in the dephasing basis and differs from the maximally mixed state $I_d/d$.
    
    Use the same rank-one projective measurement at every intervention. Its basis vectors are the columns $v_x$ of a unitary matrix $V$ in the fixed dephasing coordinates, with projectors $P_x=|v_x\rangle\langle v_x|$. The measurements are not fully compatible with dephasing, so some $P_x$ and $E_j$ do not commute. Genuine time dependence already implies this by the discussion following equation (20) of the paper.

## Source attribution

Authors: Davide Lonigro, Dariusz Chruściński

Location: Section Three dot Two, page eleven, the paragraph immediately after the proof of Proposition Three dot Three. The phase-modified Fourier bases and their squared overlaps are given in Equations Thirty-two and Thirty-three on page nine.

Lonigro and Chruściński proved sufficiency for diagonal initial states in Proposition Three dot Three and posed necessity immediately after the proof, excepting the maximally mixed system state. Trureturing later formalized a finite-dimensional counterexample to uniform squared overlap. Its zero overlap rules out every measurement in the phase-modified Fourier family.

Previous manuscript commit: `85fad3d8def86993f74474914ade71b338075d16`

## 中文题名

Lonigro–Chruściński 关于时变二阶经典退相干中相位修正傅里叶测量的猜想

## 中文题面

设 $r_j$ 为系统初态在退相干基下的对角元。将环境密度算符写成 $\sigma=\sum_{n\ge 0}q_n|b_n\rangle\langle b_n|$，其中非负权重之和为一，且当 $q_n>0$ 时 $b_n$ 为单位向量。这种表示适用于任意环境密度算符，包括无限维环境上的密度算符。

设 $U_j(s)=\exp(-isH_j)$ 为第 $j$ 个退相干分块中环境哈密顿量生成的酉群。时长为 $s$ 的联合传播子为 $\sum_j E_j\otimes U_j(s)$。对于对角的系统初态，原文式 (2) 的单时刻与双时刻联合 Lüders 概率可写成下式。两次干预之间，环境从测量后的状态继续演化。

$$
\begin{aligned}
p_1(x)&=\sum_j r_j |V_{jx}|^2,\\
p_2(y,t_2;x,t_1)
&=\sum_j r_j|V_{jx}|^2\sum_{n\ge 0}q_n
\left\|\sum_k \overline{V_{ky}}V_{kx}
 U_k(t_2-t_1)U_j(t_1-t_0)b_n\right\|^2 .
\end{aligned}
$$

假设过程具有二阶经典性。对任意 $t_0\le t_1\le t_2$，单时刻分布归一化，双时刻分布的两个边缘等于相应的单时刻分布。

$$
\sum_x p_1(x)=1,\qquad
\sum_x p_2(y,t_2;x,t_1)=p_1(y),\qquad
\sum_y p_2(y,t_2;x,t_1)=p_1(x).
$$

再假设过程确实依赖时间。存在固定的结果 $x,y$，使其双时刻概率在两组均不早于 $t_0$ 的有序测量时刻上取值不同。

允许重新标记测量结果后，测量投影是否必须来自式 (32) 的相位修正傅里叶测量族？等价地，是否必定存在模为一的复数 $a_j$ 和 $c_x$，以及结果的一个置换 $s$，使得

$$
V_{jx}=\frac{a_j c_x}{\sqrt d}
 \exp\!\left(\frac{2\pi\mathrm i\,j\,s(x)}{d}\right)
 \qquad (0\le j,x<d)?
$$

其中 $a_j$ 对应式 (32) 在退相干坐标上的相位，各测量投影只取决于对应列向量张成的直线，因此允许任意列相位 $c_x$。

## 中文假设

系统维数为 $d\ge1$，退相干基为 $(e_j)_{j=0}^{d-1}$，相应投影为 $E_j=|e_j\rangle\langle e_j|$。环境是允许为无限维的复希尔伯特空间。对每个 $j$，设 $H_j$ 为与时间无关的自伴环境哈密顿量。初始时刻 $t_0$ 为实数，联合初态 $\rho\otimes\sigma$ 是系统密度矩阵与环境密度算符的张量积。假设 $\rho$ 在退相干基下为对角矩阵，且不同于最大混合态 $I_d/d$。

每次干预均使用同一秩一投影测量。测量基向量 $v_x$ 是酉矩阵 $V$ 在固定退相干基坐标下的列，相应投影为 $P_x=|v_x\rangle\langle v_x|$。测量与退相干不完全相容，即至少有一对 $P_x$ 与 $E_j$ 不对易。由原文式 (20) 后的讨论，真实时间依赖已蕴含这一条件。

## 中文来源说明

Davide Lonigro 和 Dariusz Chruściński，《论量子退相干过程的经典性》，固定版本 arXiv:2211.02014v2。猜想见第三节第二小节第十一页，紧接命题三点三的证明，回指第九页第三十二式的相位修正傅里叶测量族。第一节第二页允许环境为无限维。

## Mathematical value

The conjecture asks whether two-time marginal consistency with genuinely time-dependent statistics forces the phase-modified Fourier measurement family for a diagonal, nonmaximally mixed initial system state.

## 中文价值说明

猜想考察系统初态在退相干基下为对角且有别于最大混合态时，具有真实时间依赖的双时刻概率若满足边缘一致性，是否必须使用相位修正傅里叶测量族。
