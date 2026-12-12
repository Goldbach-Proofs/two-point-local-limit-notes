# Hildebrand’s conjecture and two unconditional local limit theorems

**Goldbach-Proofs · Lean 4.36.0 · 12 December 2026**

[相邻约数比证明](papers/adjacent-divisor-ratio.zh.md) · [移动位移联合律证明](papers/moving-shift-joint-erdos-kac.zh.md) · [Lean statements](lean/TwoPointUnconditional.lean) · [Contributors](#contributors-and-commit-history) · [Verification](verification/README.md)

**据我们截至 2026 年 12 月 12 日查到的公开文献，本仓库首次给出了 Hildebrand 猜想如下加强形式的无条件证明。** 固定互素正奇数 $a,b$，令 $U=\log\log X$。对每个充分大的实数 $X$，相邻约数个数之比为 $2^m a/b$ 的频率服从高斯局部律，绝对误差 $O_{a,b}(U^{-5/8})$ 对所有整数 $m$ 同时成立。“首次”仅指这组条件同时成立的结论。[证明思路对比](#proof-comparison) · [完成时间线](#timeline)

**Hildebrand 原猜想**问的是，在 $1\le n\le X$ 中，有多少对相邻整数 $n,n+1$ 的正约数个数相等？记正约数个数为 $\tau(n)$。在[相邻约数比定理](lean/TwoPointUnconditional.lean)中取 $a=b=1$、$m=0$，对每个充分大的实数 $X$ 都有

$$
\#\{1\le n\le X:\tau(n)=\tau(n+1)\}
=\frac{c_1 X}{2\sqrt{\pi U}}+O\!\left(\frac{X}{U^{5/8}}\right),\qquad c_1>0.
$$

**第二项定理**给出固定等差数列上的二维 Erdős–Kac 局部极限定理。它估计 $n$ 和 $n+h$ 的素因子个数同时取两个指定整数值的频率，允许间隔 $h$ 随 $X$ 增长。

**To our knowledge as of 12 December 2026, this is the first unconditional proof of the following strengthening of Hildebrand’s conjecture.** For fixed coprime positive odd $a,b$, the Gaussian law for the ratio $2^m a/b$ holds at every sufficiently large real cutoff $X$, with absolute error $O_{a,b}((\log\log X)^{-5/8})$ in the normalized count, uniformly over all integers $m$.

Hildebrand’s conjecture on consecutive integers with equally many divisors follows by setting $a=b=1$ and $m=0$ in the first theorem. Terence Tao and Joni Teräväinen ([Theorem 1.7 and Remarks 4.2](https://arxiv.org/html/2512.01739v2)) obtained the equality asymptotic and a uniform divisor-ratio law outside an exceptional set of scales. [Stefan Ringer’s Corollary 4.7](https://hexagonmath.org/pdf/2612.01141v1#page=27) gives an all-scales asymptotic for each fixed positive rational ratio. The equality case with the displayed error bound is already in [Visio-Vanitas’s upstream theorem](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/UnconditionalMain.lean#L149-L156).

The application proofs by [lXiaoSel1](https://github.com/lXiaoSel1/two-point-local-limit-notes/tree/9c4f1e249c4166af9ad739db46807ac317e93a2b/lean) use the analytic framework of [Visio-Vanitas](https://github.com/Visio-Vanitas/all-scales-eps-elliott/tree/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960). This edition supplies all four analytic arguments by proof. Neither result assumes GRH. The four application lemmas contributed by **Hengbote** and **nero-oss** are separate from those analytic arguments. See [credits, upstream authors and AI disclosure](CREDITS.md).

## 1. Adjacent divisor ratios

Write $U=\log\log X$ and let $\tau(n)$ count positive divisors. Fix coprime positive odd integers $a,b$. For every sufficiently large real $X$, uniformly in **all** $m\in\mathbb Z$,

$$
\frac{1}{X}\#\left\{1\le n\le X:\frac{\tau(n+1)}{\tau(n)}=2^m\frac{a}{b}\right\}
=c_{a/b}\frac{e^{-m^2/(4U)}}{2\sqrt{\pi U}}+O_{a,b}(U^{-5/8}).
$$

The positive constant is the natural density of $b\,\mathrm{odd}(\tau(n+1))=a\,\mathrm{odd}(\tau(n))$, where $\mathrm{odd}$ removes powers of two. The [constant theorem](lean/TwoPointConstant.lean) identifies this density with the probability of the corresponding event in the prime model, for both the absolute and relative estimates.

<a id="proof-comparison"></a>

### 相较 Ringer 推论 4.7，证明的关键差别在哪里？

两边都用傅里叶反演分开高频和低频，并用素数概率模型估计低频。高频中，整数平移只引入模为 1 的相位。**关键差别在低频部分如何处理随 $X$ 移动的目标格点。**

- **Ringer 固定指数后取极限。** [推论 4.7](https://hexagonmath.org/pdf/2612.01141v1#page=27) 固定比值。[附录 C，第 76–79 页](https://hexagonmath.org/pdf/2612.01141v1#page=76) 用两个独立泊松变量之差的分布（Skellam 分布）估计局部概率。引理 C.2 以中心点概率 $p_0$ 提取主项。奇数部分先按素数和赋值截断，取尺度极限后再移除截断。对固定 $m$，高斯因子 $e^{-m^2/(4U)}$ 趋于 1。
- **本仓库保留移动格点。** 按相邻两数的小素因子部分分成类型 $j$，每类保留自己的目标 $t_j=m+s_j$。先用可求和的包络估计截去大素因子的误差，再用平滑核估计局部概率。两次筛法估计都对全部类型一起进行，避免按类型数累加误差。最后用高斯密度的统一导数界将各类主项从 $m+s_j$ 移回 $m$，保留完整的 $e^{-m^2/(4U)}$。见[证明第 3–5 节，式 (7)–(14)](papers/adjacent-divisor-ratio.zh.md)、[Lean 低频估计](lean/Item1/Band.lean)和[主定理](lean/Item1/Main.lean)。

**一个检验两种结论差别的例子。** 取 $m=\lfloor 2\sqrt U\rfloor$。本定理推出，比值 $2^m a/b$ 的出现频率与比值 $a/b$ 的出现频率之比趋于 $e^{-1}$。单凭逐个固定 $m$ 的渐近式无法推出这个极限。这里比较的是两篇文章已给出的结论和推导步骤，尚未判断 Ringer 的方法能否进一步推广。

<a id="timeline"></a>

### 完成时间线 · Proof timeline

以下为北京时间（UTC+8）的 Git 提交时间。各阶段区分了条件性推导、上游解析输入以及最终无条件证明。提交时间记录代码版本，无法确定最早发现时间。

| 时间 | 里程碑 | 提交 |
|---|---|---|
| 2026-12-11 12:53:54 | lXiaoSel1 提交两篇条件性证明原稿，列出四项解析假设。 | [`598e10ee`](https://github.com/lXiaoSel1/two-point-local-limit-notes/commit/598e10eeda73b06aba70b5e33b9f24559de9fd4d) |
| 2026-12-11 14:06:25–14:28:57 | 社区 CI 记录 nero-oss 与 Hengbote 的四条应用引理。它们与四项解析假设分属不同的证明步骤。 | [`c03ac7b2`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c03ac7b2fd7241b7f68c42e9187b466aa6bafbb9) [`00716184`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/007161843a9f0788f626b1af406cedfab8ce6418) [`37447217`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/374472170952d7aae25c469305e042e37d1a044e) [`48c8a739`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/48c8a739ca554db65c7c283b91016563bdb00d60) |
| 2026-12-11 15:50:25 | Visio-Vanitas 在上游集成解析输入，并给出相邻约数个数相等的无条件定量定理。 | [`c0eb4c84`](https://github.com/Visio-Vanitas/all-scales-eps-elliott/commit/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960) |
| 2026-12-11 23:23:37 | lXiaoSel1 提交两项应用的 Lean 证明，定理仍以四项解析输入为参数。 | [`e72a0532`](https://github.com/lXiaoSel1/two-point-local-limit-notes/commit/e72a053267dbb687176615c0449968b9caa49cf9) |
| **2026-12-12 21:10:50** | **本仓库提交无条件版本**，将四项输入的证明代入应用定理，核对密度常数，并收录 369 个模块的内核重放记录。 | [`77808b9c`](https://github.com/Goldbach-Proofs/two-point-local-limit-notes/commit/77808b9c2e9059f106b15d7fb638f53d0da4db10) |

[复现报告](https://github.com/Goldbach-Proofs/two-point-local-limit-notes/discussions/1)记录了对该无条件版本的重新编译、公理审计和内核重放。[贡献者明细](#contributors-and-commit-history)列出各上游模块的来源。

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
