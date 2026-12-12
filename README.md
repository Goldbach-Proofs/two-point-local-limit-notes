# Hildebrand’s conjecture and two unconditional local limit theorems

**Goldbach-Proofs · Lean 4.36.0 · 12 December 2026**

[相邻约数比证明](papers/adjacent-divisor-ratio.zh.md) · [移动位移联合律证明](papers/moving-shift-joint-erdos-kac.zh.md) · [Lean statements](lean/TwoPointUnconditional.lean) · [Contributors](#contributors-and-commit-history) · [Verification](verification/README.md)

**第一项定理无条件证明了 Hildebrand 猜想的一个加强形式。** 这个猜想问的是，在 $1\le n\le X$ 中，有多少对相邻整数 $n,n+1$ 的正约数个数相等？记正约数个数为 $\tau(n)$，令 $U=\log\log X$。在[相邻约数比定理](lean/TwoPointUnconditional.lean)中取 $a=b=1$、$m=0$，对每个充分大的实数 $X$ 都有

$$
\#\{1\le n\le X:\tau(n)=\tau(n+1)\}
=\frac{c_1 X}{2\sqrt{\pi U}}+O\!\left(\frac{X}{U^{5/8}}\right),\qquad c_1>0.
$$

**加强在哪里？** [Ringer 的推论 4.7](https://hexagonmath.org/pdf/2612.01141v1#page=27) 已给出每个固定正有理比值的全尺度渐近式。本仓库进一步给出归一化频率的明确误差界 $O_{a,b}(U^{-5/8})$。在比值 $2^m a/b$ 中固定互素正奇数 $a,b$ 后，指数 $m$ 可随 $X$ 变化，同一误差界对所有整数 $m$ 成立。上面的相等特例及其误差界已见于 [Visio-Vanitas 的上游证明](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/UnconditionalMain.lean#L149-L156)。

**第二项定理**给出固定等差数列上的二维 Erdős–Kac 局部极限定理。它估计 $n$ 和 $n+h$ 的素因子个数同时取两个指定整数值的频率，允许间隔 $h$ 随 $X$ 增长。

**Hildebrand’s conjecture** on consecutive integers with equally many divisors follows by setting $a=b=1$ and $m=0$ in the first theorem. Terence Tao and Joni Teräväinen ([Theorem 1.7 and Remarks 4.2](https://arxiv.org/html/2512.01739v2)) obtained the equality asymptotic and a uniform divisor-ratio law outside an exceptional set of scales. [Stefan Ringer’s Corollary 4.7](https://hexagonmath.org/pdf/2612.01141v1#page=27) gives an all-scales asymptotic for each fixed positive rational ratio. Here the error bound holds for **every sufficiently large cutoff and all integer exponents simultaneously**. The equality case with the displayed error bound is already in [Visio-Vanitas’s upstream theorem](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/UnconditionalMain.lean#L149-L156).

The application proofs by [lXiaoSel1](https://github.com/lXiaoSel1/two-point-local-limit-notes/tree/9c4f1e249c4166af9ad739db46807ac317e93a2b/lean) use the analytic framework of [Visio-Vanitas](https://github.com/Visio-Vanitas/all-scales-eps-elliott/tree/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960). This edition supplies all four analytic arguments by proof. Neither result assumes GRH. The four application lemmas contributed by **Hengbote** and **nero-oss** are separate from those analytic arguments. See [credits, upstream authors and AI disclosure](CREDITS.md).

## 1. Adjacent divisor ratios

Write $U=\log\log X$ and let $\tau(n)$ count positive divisors. Fix coprime positive odd integers $a,b$. For every sufficiently large real $X$, uniformly in **all** $m\in\mathbb Z$,

$$
\frac{1}{X}\#\left\{1\le n\le X:\frac{\tau(n+1)}{\tau(n)}=2^m\frac{a}{b}\right\}
=c_{a/b}\frac{e^{-m^2/(4U)}}{2\sqrt{\pi U}}+O_{a,b}(U^{-5/8}).
$$

The positive constant is the natural density of $b\,\mathrm{odd}(\tau(n+1))=a\,\mathrm{odd}(\tau(n))$, where $\mathrm{odd}$ removes powers of two. The [constant theorem](lean/TwoPointConstant.lean) identifies this density with the probability of the corresponding event in the prime model, for both the absolute and relative estimates.

## 2. Moving shifts in an arithmetic progression

Choose $F_1,F_2$ independently from $\omega$ (distinct prime factors) and $\Omega$ (prime factors counted with multiplicity). There is an absolute $c>0$ such that for each fixed integer $\ell\ge1$, for all sufficiently large real $X$,

$$
\frac{\ell}{X}\#\{1\le n\le X:\ n\equiv b\pmod\ell,\ F_1(n)=k_1,\ F_2(n+h)=k_2\}
=\frac{e^{-R}}{2\pi U}+O_\ell(U^{-9/8}),
$$

$$
R=\frac{(k_1-U)^2+(k_2-U)^2}{2U}.
$$

The estimate is uniform in integers $1\le h\le\exp(c\sqrt U)$, every residue $b$ including nonunits, the four choices of functions and all integer pairs $(k_1,k_2)$. Only $n$ is bounded by $X$. The modulus is fixed before the threshold and error constant are chosen.

For both results the relative error is $O(U^{-\delta})$ in the central window where the corresponding exponent $m^2/(4U)$ or $R$ is at most $(1/8-\delta)\log U$, for $0<\delta<1/8$. The implicit constants keep their respective parameter dependencies.

## Proof map

| Use | Entry |
|---|---|
| Divisor-ratio law and central window | [ElliottItem1](lean/TwoPointUnconditional.lean) · [application](lean/Item1/Main.lean) |
| Model probability and shared multiplier | [adjacent_divisor_ratio_with_probability](lean/TwoPointConstant.lean) |
| Moving-shift law and central window | [ElliottItem4](lean/TwoPointUnconditional.lean) · [application](lean/Item4/Main.lean) |
| Explicit counts, normalizations and ranges checked by fresh import | [TwoPointAudit](lean/TwoPointAudit.lean) |
| Modulo 5, Coleman–VK, MRT and OpenAI 007 inputs | [AllDischargedInputs at c0eb4c84](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/AllDischargedInputs.lean) |

## Reproduce

Install Python 3.10+ and Lean via elan. Use a clean checkout. The fetch step downloads source files from two public pinned revisions and checks their SHA-256 digests. No user token or precompiled project binary is needed.

~~~sh
python scripts/fetch.py
lake exe cache get
lake build
lake env lean --trust=0 Audit.lean
~~~

The build is substantial. The Mathlib cache is optional if you build dependencies locally. A second run of the fetcher rechecks the installed files. Use **python scripts/fetch.py --check** for offline source verification. See [verification instructions and recorded scope](verification/README.md) for the independent kernel replay.

These results have been checked locally. Neither manuscript has undergone human peer review.

## Contributors and commit history

The tables trace the two results through 11 contributors across five repositories. Times are Git committer timestamps in **Beijing time (UTC+08:00)**. Each hash links to the corresponding commit. For community proofs, the time records when CI committed the verified module. It does not establish when the proof was discovered or first submitted.

以下按贡献列出相关提交，时间均为北京时间（UTC+8）。社区证明采用 CI 写入各模块的时间。点击短哈希可查看原始提交。完整署名、文献来源和 AI 使用说明见 [CREDITS.md](CREDITS.md)。

### Manuscripts, framework and release

| Contributor | Contribution | Committed (UTC+8) | Commit |
|---|---|---|---|
| [lXiaoSel1](https://github.com/lXiaoSel1) | Original manuscripts on both local limit laws | 2026-12-11 12:53:54 | [`598e10ee`](https://github.com/lXiaoSel1/two-point-local-limit-notes/commit/598e10eeda73b06aba70b5e33b9f24559de9fd4d) |
| [Visio-Vanitas](https://github.com/Visio-Vanitas) | All-scales Elliott framework and integration of the analytic inputs | 2026-12-11 15:50:25 | [`c0eb4c84`](https://github.com/Visio-Vanitas/all-scales-eps-elliott/commit/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960) |
| [lXiaoSel1](https://github.com/lXiaoSel1) | Conditional Lean proofs of both application theorems | 2026-12-11 23:23:37 | [`e72a0532`](https://github.com/lXiaoSel1/two-point-local-limit-notes/commit/e72a053267dbb687176615c0449968b9caa49cf9) |
| [lXiaoSel1](https://github.com/lXiaoSel1) | Unconditional release, model probability identification and kernel replay | 2026-12-12 21:10:50 | [`77808b9c`](https://github.com/Goldbach-Proofs/two-point-local-limit-notes/commit/77808b9c2e9059f106b15d7fb638f53d0da4db10) |

### Application lemmas

| Contributor | Contribution | Committed (UTC+8) | Commit |
|---|---|---|---|
| [nero-oss](https://github.com/nero-oss) | Prime-valuation moment estimate | 2026-12-11 14:06:25 | [`c03ac7b2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c03ac7b2fd7241b7f68c42e9187b466aa6bafbb9) |
| [nero-oss](https://github.com/nero-oss) | Exceptional-product kernel transfer | 2026-12-11 14:15:44 | [`00716184`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/007161843a9f0788f626b1af406cedfab8ce6418) |
| [Hengbote](https://github.com/Hengbote) | Marked joint kernel transfer | 2026-12-11 14:19:13 | [`37447217`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/374472170952d7aae25c469305e042e37d1a044e) |
| [nero-oss](https://github.com/nero-oss) | Removal of smoothing for marked pairs | 2026-12-11 14:28:57 | [`48c8a739`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/48c8a739ca554db65c7c283b91016563bdb00d60) |

### Upstream analytic proofs and libraries

The two library entries identify the revisions of the named files used here. Both files match their upstream Git blobs.

| Contributor | Contribution | Committed (UTC+8) | Commit |
|---|---|---|---|
| [lixiang90](https://github.com/lixiang90) | Siegel–Walfisz module | 2026-11-25 12:12:35 | [`f4970760`](https://github.com/lixiang90/AnalyticNumberTheory-Lean/commit/f49707605efb659457e85c8999c0659d5c562405) |
| [lixiang90](https://github.com/lixiang90) | Vinogradov–Korobov strips for Dirichlet L-functions | 2026-11-25 13:29:47 | [`2b8e66bf`](https://github.com/lixiang90/AnalyticNumberTheory-Lean/commit/2b8e66bfb3279c974c23cdea68b24635d5b8baf6) |
| [vege114514](https://github.com/vege114514) | Fundamental sieve | 2026-12-08 16:52:04 | [`9580a43b`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/9580a43b848a2d1a325eed5402a745b7a462f7f4) |
| [chiyahoho](https://github.com/chiyahoho) | Uniform smooth-number estimate | 2026-12-10 01:53:07 | [`fa68b33f`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fa68b33f6060064be2feaaa45405a98678bf882a) |
| [WhymustIhaveaname](https://github.com/WhymustIhaveaname) | Base bridge for the trace estimate | 2026-12-11 01:17:54 | [`cfb77166`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cfb771662aad417942aada8c6fad69693d9c7d1b) |
| [mathjiajia](https://github.com/mathjiajia) | Truncated site weights | 2026-12-11 03:21:07 | [`8c9158da`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8c9158dadf5a7886e8ce84c69b4f3a9e5815cfbd) |
| [ZhiliZeng6648](https://github.com/ZhiliZeng6648) | Deleted-envelope estimate | 2026-12-11 08:31:59 | [`06999c22`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/06999c22c780576c7d285c300ab2624662a1ac88) |
| [YuukiYuri-Code](https://github.com/YuukiYuri-Code) | Wordwise trace estimate | 2026-12-11 11:45:03 | [`dbc2eccf`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/dbc2eccfd57255ac39f83fb6640ed2e470731d41) |
| [nero-oss](https://github.com/nero-oss) | MRT short exponential sums | 2026-12-11 14:44:31 | [`74204b23`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/74204b232a43fda50693fbf806a8d82674521eff) |
