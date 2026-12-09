# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lonigro–Chruściński conjecture on mutual unbiasedness in finite-dimensional two-classical dephasing

## Original statement

    For the finite system and bath described in the assumptions, define the joint Hamiltonian, unitary evolution and Lüders measurement update by the following formulas.
    
    $$
    \begin{aligned}
    H &= \sum_j E_j\otimes H_j, \qquad U(s)=\exp(-isH),\\
    \mathcal U_s(X)&=U(s)XU(s)^\dagger,\\
    \mathcal L_x(X)&=(P_x\otimes I_m)X(P_x\otimes I_m).
    \end{aligned}
    $$
    
    The one- and two-time laws from equation (2) are given by the joint traces
    
    $$
    \begin{aligned}
    p_1(y,t)&=\operatorname{tr}\!\left[\mathcal L_y\mathcal U_{t-t_0}(\rho\otimes\sigma)\right],\\
    p_2(y,t_2;x,t_1)&=\operatorname{tr}\!\left[
    \mathcal L_y\mathcal U_{t_2-t_1}\mathcal L_x\mathcal U_{t_1-t_0}(\rho\otimes\sigma)
    \right].
    \end{aligned}
    $$
    
    Assume two-classicality. For every $t_0\le t_1\le t_2$, the one-time law is normalized and the two-time law has both prescribed marginals.
    
    $$
    \begin{aligned}
    \sum_x p_1(x,t_1)&=1,\\
    \sum_x p_2(y,t_2;x,t_1)&=p_1(y,t_2) \qquad \text{for every }y,\\
    \sum_y p_2(y,t_2;x,t_1)&=p_1(x,t_1) \qquad \text{for every }x.
    \end{aligned}
    $$
    
    Assume also genuine two-time dependence. There exist fixed outcomes $x,y$ and two ordered pairs $(t_1,t_2)$ and $(t_1^\prime,t_2^\prime)$, each at or after $t_0$, such that $p_2(y,t_2;x,t_1)\ne p_2(y,t_2^\prime;x,t_1^\prime)$.
    
    Must the measurement basis and the dephasing basis be mutually unbiased for every such protocol, as expressed by the following condition?
    
    $$
    |\langle e_j,v_x\rangle|^2=|V_{jx}|^2=\frac1d
    \qquad (0\le j,x<d).
    $$

## Source or original work

    Lonigro and Chruściński pose the necessity conjecture in §3.2 of arXiv:2211.02014v2, p. 11, immediately after the proof of Proposition 3.3. The target asks whether the squared-overlap condition in (33), a property of the Fourier family in (32), is necessary for finite baths.

## Definitions and assumptions

    Let $d,m$ be finite dimensions, with system $\mathbb C^d$ and bath $\mathbb C^m$. Let $(e_j)_{j=0}^{d-1}$ be the dephasing basis and $E_j=|e_j\rangle\langle e_j|$. For each $j$, let $H_j$ be a time-independent Hermitian matrix on the bath. The initial system and bath states are density matrices $\rho$ and $\sigma$, respectively, meaning positive semidefinite matrices of trace one. Assume $\rho$ is diagonal in the dephasing basis and $\rho\ne I_d/d$.
    
    Use the same rank-one projective measurement at every intervention. Its basis vectors are the columns $v_x$ of a unitary matrix $V$ in dephasing coordinates, and $P_x=|v_x\rangle\langle v_x|$. Assume $P_xE_j\ne E_jP_x$ for some $x,j$. The initial time $t_0$ is any real number. The joint state starts at $\rho\otimes\sigma$ and undergoes the unitary evolution and measurement updates below. The post-measurement joint state supplies the input to the next period of evolution.
