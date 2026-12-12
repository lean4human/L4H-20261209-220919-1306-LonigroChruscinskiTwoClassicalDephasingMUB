# Lonigro–Chruściński conjecture on phase-modified Fourier measurements in time-dependent two-classical dephasing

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

# Lean4Human Proof Workspace

**English** · [简体中文](#简体中文)

Use this template to host one mathematical proposition `P`. The target registry starts empty. A maintainer registers the source, its exact location and the Lean statement. Contributors can then submit a proof of either `P` or `¬ P`. To see which versions of the Books template and the Mathesis layer are installed, run `./tbook template status` from the repository root.

Browse the Lean4Human problem catalog. [English catalog](https://lean4human.org/en/problems) · [简体中文题库](https://lean4human.org/zh/problems)

## Set up a workspace

The template already contains the proof workflows and pinned Lean environment. If you used **Use this template** to create a repository, bind the empty registry and both tool configuration files to its repository name before registering a target. Then check the installed layout from the repository root. [Instance setup](PROJECT.md#merge-rules-for-proof-prs) · [How to register a proposition](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

The layout check reads `lean/targets.json`. With an empty registry, it reports `workspace-installed` and `research_ready: false`. Proof submissions open once the maintainer registers the target and marks it ready. The proposition is undecided while there is no verified solution, including after a failed build. A verified proof of the proposition gives `proved`. A verified proof of its negation gives `disproved`.

A proof can opt into the official trureturing library. The proof workflow resolves the version requested in the solution. [Choose an upstream version](lean/PROOF_SUBMISSION.md#use-a-theorem-from-trureturing)

## Try the examples

- Copy the Mathesis LaTeX manuscript to your writing directory and supply your authors, statement and references. [Sample manuscript](docs/layer-mathesis/manuscript/note.tex)
- With Lean installed, run `lake exe cache get && lake build Solution` inside `lean/demo/` to compile a proof of the binomial square identity for all integers. The demo is a standalone practice exercise. [Demo statement](lean/demo/Target.lean) · [Worked proof](lean/demo/Solution.lean)

## Submit a proof

1. Find the ready target ID and source location in `lean/targets.json`. Read the exact proposition in `lean/targets/<id>/Target.lean`.
2. To prepare a local editor workspace, run `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` from the repository root, using the registered ID.
3. Import `Target` in `lean/proofs/<id>/Solution.lean`. To prove the proposition, declare `wishpool_solution : wishpool_target_prop`. To disprove it, declare `wishpool_disproof : ¬ wishpool_target_prop`. If you have a counterexample, use it to derive the negation in Lean. Place any helper modules under `lean/proofs/<id>/Modules/`.
4. Enable Actions in your fork and push the branch containing your solution and helpers. In your fork’s Actions tab, open the **Paper target contribution** run for the commit you pushed and check the **Fork proof precheck** job. Once it passes for your latest commit, open a pull request against `main`. If you opened one early, close it and open a new PR from the same branch. You can also reopen the original PR to keep its discussion. Read **Mathesis paper proof** on the current PR commit. Open the linked run to see the original proof receipt. In a Lean4Human topic, the portal records whether Lean verified the proposition or its negation.

For a worked submission and the repository's branch and PR conventions, see the [proof submission guide](lean/PROOF_SUBMISSION.md) and [contributing guide](PROJECT.md#contributing). Contributors confirm CC BY 4.0 for original proof contributions in the PR body. [Content contribution terms](PROJECT.md#content-contribution-terms)

In a Lean4Human topic repository, the first verified proof or disproof merged into protected `main` settles the proposition. Lean4Human permanently records the author's GitHub identity in its ledger using the account's immutable numeric ID, and the author becomes the topic maintainer. After that merge, only the first author or users with write, maintain, or admin access to the topic repository may submit CI-verified updates. Lean4Human automatically closes PRs targeting `main` from other authors. [Attribution and merge rules](https://github.com/the-omega-institute/lean4human/issues/133)

Learn how Lean4Human verifies and credits proofs, and see who contributed the first accepted solutions. [Lean4Human Story](https://lean4human.org/en/story) · [Community Honors Leaderboard](https://lean4human.org/en/leaderboard)

Link the GitHub account you use to submit proofs to see your first accepted solutions and later verified PRs under **My verified solutions**. [Account](https://lean4human.org/en/account)

To correct credit for a proof or disproof, select **Report an attribution error on GitHub (public)** on its problem page.

In the A008365 example, the maintainer registered Detlefs's conjecture and a contributor used 17 as a counterexample. The solution-only PR received a `disproved` receipt. GitHub blocked a separate PR that also changed the target. [Registered proposition](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [Verified disproof](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [Rejected target change](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)

## 简体中文

[English](#lean4human-proof-workspace) · **简体中文**

这个模板为每个下游项目接收一个命题 `P`。模板自带空的目标登记表。创建项目后，维护者提交命题原文、出处和 Lean 陈述，贡献者可以用 Lean 证明 `P` 或 `¬ P`。克隆后，在仓库根目录用 `./tbook template status` 查看书库和 Mathesis 两层的安装状态。

可在 Lean4Human 题库浏览命题。[简体中文题库](https://lean4human.org/zh/problems) · [English catalog](https://lean4human.org/en/problems)

### 初始化与本地检查

模板已包含证明工作流和固定版本的 Lean 环境。手动从模板建仓后，先将空的命题登记表和两份工具配置绑定到新仓，再从仓库根目录检查布局。[实例初始化](PROJECT.md#命题-pr-的合并规则) · [命题准备指南](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

布局检查读取 `lean/targets.json`。登记表为空时，安装报告为 `workspace-installed`、`research_ready: false`。维护者登记并开放唯一命题后才接受证明。登记后，解答可以暂空，结论为待定。Lean 验证原命题后记为成立（`proved`），验证同一命题的否定后记为不成立（`disproved`）。编译失败时仍为待定。

解答可以按需启用 trureturing 官方库。证明工作流在验证本次提交时解析解答指定的版本。[选择上游版本](lean/PROOF_SUBMISSION.md#使用-trureturing-定理)

### 本地样稿与 Lean demo

- `docs/layer-mathesis/manuscript/note.tex` 是 Mathesis 的 LaTeX 样稿。复制到自己的写作目录，填写实际作者、陈述和参考文献。
- `lean/demo/` 是初始化安装的独立 Lean 练习。已安装 Lean 的贡献者可以在该目录运行 `lake exe cache get && lake build Solution`，编译对任意整数成立的完全平方公式。这个练习的命题与解答只用于演示。[命题](lean/demo/Target.lean) · [解答](lean/demo/Solution.lean)

### 提交证明

1. 从 `lean/targets.json` 找到已开放的命题 ID 与原文定位，并阅读 `lean/targets/<id>/Target.lean`。
2. 可在仓库根目录运行 `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` 生成供编辑器使用的 Lake 工作区。将 `<id>` 换成登记表中的 ID。
3. 在 `lean/proofs/<id>/Solution.lean` 导入 `Target`，选择一个方向。证明原命题时声明 `wishpool_solution : wishpool_target_prop`，否证时声明 `wishpool_disproof : ¬ wishpool_target_prop`。给出反例时，用它推出原命题的否定。需要辅助模块时放在 `lean/proofs/<id>/Modules/`。
4. 在自己的 fork 启用 Actions，推送只包含解答及辅助模块的分支。在 fork 的 Actions 页面打开本次提交的 **Paper target contribution** 运行，确认最新提交的 **Fork proof precheck** 通过后，向题仓的 `main` 发起 PR。如果已经提前开了 PR，关闭后从同一分支新开一个即可。想保留讨论，也可以重新打开原 PR。查看当前提交的 **Mathesis paper proof** 检查结果。打开对应运行可查看原始回执。在 Lean4Human 题仓中，门户记录 Lean 验证的是原命题还是其否定。

具体示例见 [Mathesis 解答提交指南](lean/PROOF_SUBMISSION.md)。提交人在 PR 正文确认对原创证明贡献采用 CC BY 4.0。[内容共创协议](PROJECT.md#内容共创协议) · [贡献与协作规范](CONTRIBUTING.md)

在 Lean4Human 题仓中，首个通过验证并合入受保护 `main` 分支的证明或否证确定命题的结论。Lean4Human 用作者 GitHub 账号不可变的数字 ID 将其身份永久记入账本，作者成为题仓维护者。此后，只有首证作者或拥有该题仓 `write`、`maintain` 或 `admin` 权限的用户可以提交经 CI 验证的更新。Lean4Human 会自动关闭其他作者发往 `main` 的 PR。[署名与合并规则](https://github.com/the-omega-institute/lean4human/issues/133)

了解 Lean4Human 如何核验证明和记录署名，也可以查看首证贡献者。[Lean4Human 的故事](https://lean4human.org/zh/story) · [社区荣誉榜](https://lean4human.org/zh/leaderboard)

绑定提交证明时使用的 GitHub 账户，即可在「我的已验证解答」中查看获接纳的首解和后续通过验证的 PR。[用户中心](https://lean4human.org/zh/account)

如需更正证明或否证的署名，请在对应题页选择「向 GitHub 公开反馈署名错误」。

A008365 示例先固定 Detlefs 猜想，再用 17 构造反例。只提交解答的 PR 得到了 `disproved` 回执；另一条 PR 同时改动了目标文件，GitHub 阻止了合并。[登记命题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [提交否证](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [拒绝改题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)
