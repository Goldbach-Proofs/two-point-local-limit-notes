# Two unconditional local limit theorems

**Goldbach-Proofs · Lean 4.36.0 · 12 December 2026**

[相邻约数比证明](papers/adjacent-divisor-ratio.zh.md) · [移动位移联合律证明](papers/moving-shift-joint-erdos-kac.zh.md) · [Lean statements](lean/TwoPointUnconditional.lean) · [Contributors](CREDITS.md) · [Verification](verification/README.md)

本仓库收录两项无条件局部极限定理。第一项允许相邻约数个数之比中的二次幂指数随截点变化。第二项允许两个整数的间隔随截点增长，并在固定等差数列上同时控制两端的素因子计数。两项结论均适用于每个充分大的实数截点。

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
