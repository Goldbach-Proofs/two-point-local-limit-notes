# Contributors and sources

**[lXiaoSel1](https://github.com/lXiaoSel1)** published the [original manuscripts](https://github.com/lXiaoSel1/two-point-local-limit-notes/tree/598e10eeda73b06aba70b5e33b9f24559de9fd4d) and the [conditional Lean development](https://github.com/lXiaoSel1/two-point-local-limit-notes/tree/9c4f1e249c4166af9ad739db46807ac317e93a2b/lean). The Goldbach-Proofs edition combines those application proofs with four proven analytic inputs. It identifies the same model probability in both divisor-ratio estimates and checks the expanded statements in a separate module.

**[Visio-Vanitas](https://github.com/Visio-Vanitas/all-scales-eps-elliott/tree/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960)** developed the all-scales Elliott framework and integrated the analytic inputs, including those for the joint law at shift one and moving-shift differences. This edition uses the resulting proofs at the pinned revision.

## Contributions to the two applications

The following four application lemmas are imported through [CommunityInputs122](lean/CommunityInputs122.lean). They are distinct from the four analytic inputs supplied by Visio's integration.

| Contributor | Contribution | Public source |
|---|---|---|
| [Hengbote](https://github.com/Hengbote) | Marked joint kernel transfer | [PR 9852](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9852) |
| [nero-oss](https://github.com/nero-oss) | Marked smooth-pair unsmoothing | [PR 9856](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9856) |
| [nero-oss](https://github.com/nero-oss) | Exceptional-product kernel transfer | [PR 9851](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9851) |
| [nero-oss](https://github.com/nero-oss) | Prime-valuation moment | [PR 9848](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9848) |

## Upstream formalizations

Contributor links below point to the public module commits or source library. Names identify the accounts associated with the formal contributions. Full histories and notices are maintained upstream.

| Contributor | Contribution |
|---|---|
| [vege114514](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/9580a43b848a2d1a325eed5402a745b7a462f7f4) | Fundamental sieve |
| [chiyahoho](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fa68b33f6060064be2feaaa45405a98678bf882a) | Uniform smooth-number estimate |
| [nero-oss](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/74204b232a43fda50693fbf806a8d82674521eff) | MRT short-exponential proof |
| [YuukiYuri-Code](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/dbc2eccfd57255ac39f83fb6640ed2e470731d41) | Wordwise trace proof |
| [WhymustIhaveaname](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cfb771662aad417942aada8c6fad69693d9c7d1b) | Base bridge imported by the trace argument |
| [ZhiliZeng6648](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/06999c22c780576c7d285c300ab2624662a1ac88) | Deleted-envelope proof |
| [mathjiajia](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8c9158dadf5a7886e8ce84c69b4f3a9e5815cfbd) | Truncated-site-weight proof |
| [lixiang90](https://github.com/lixiang90/AnalyticNumberTheory-Lean) | AnalyticNumberTheory-Lean, including Siegel–Walfisz and Vinogradov–Korobov results |

See the upstream attribution files for [sieve and smooth-number modules](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/GoldbachProofs/ATTRIBUTION.md), [Goldbach community proofs](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/Vendor/GoldbachProofs/ATTRIBUTION.md) and [AnalyticNumberTheory-Lean](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/Vendor/AnalyticNumberTheory/ATTRIBUTION.md). The [source manifest](sources.json) records module paths and hashes. External code remains under its respective upstream terms.

## Mathematical background

The mathematical route also builds on the [OpenAI ordinary two-point correlation work](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026), [Tao and Teräväinen's quantitative correlations and prime-factor results](https://arxiv.org/abs/2512.01739), [Jovan Andreevski's joint local-limit theorem](https://arxiv.org/abs/2610.28328), [Cédric Pilatte's quantitative two-point work](https://arxiv.org/abs/2310.19357), and the [Matomäki–Radziwiłł–Tao short-exponential theorem](https://arxiv.org/abs/1503.05121). We also acknowledge the analytic results of M. D. Coleman, Dimitris Koukoulopoulos, John Friedlander and Henryk Iwaniec, and E. R. Canfield, Paul Erdős and Carl Pomerance used in the prime-sum, sieve and smooth-number inputs, as documented in the [pinned Visio manuscript](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/paper/main.tex) and its [bibliography](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/paper/refs.bib). We thank the authors and maintainers of [Mathlib](https://github.com/leanprover-community/mathlib4). The eight analytic inputs and their formal source paths are itemized in the [pinned Visio README](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/README.md).

The manuscripts discuss [Stefan Ringer's fixed-ratio asymptotics](https://hexagonmath.org/pdf/2612.01141v1#page=27) and the earlier divisor-ratio results of Sean Eberhard. We also thank the developers of [Lean](https://github.com/leanprover/lean4) and the Goldbach community and verification infrastructure.

## AI use and review

The original manuscripts disclose AI drafting and separate AI review. This edition used OpenAI Codex for integration, documentation, checks and review. The public proof records carry their own contributor and tool information. Formal verification concerns the Lean statements. The papers have not undergone human peer review. The qualified priority statement in the README concerns only the uniform quantitative divisor-ratio law. It reflects the literature reviewed by this edition and implies no endorsement by cited contributors.
