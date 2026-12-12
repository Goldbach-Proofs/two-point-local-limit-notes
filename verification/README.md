# Verification record

Checked 12 December 2026 on Windows with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [manifest](../sources.json) lists 369 proof modules. There are 23 application modules from the original repository, three modules for this edition, 339 from Visio's pinned tree including its vendors, and four additional Goldbach proofs.

## What was run

1. Used the public fetcher in an initially unhydrated checkout. All 343 external sources and 26 local proof sources matched the manifest. The Lean toolchain, Lake configuration and dependency resolution were checked. The project uses ordinary Lean files.
2. Recompiled TwoPointUnconditional, TwoPointConstant and TwoPointAudit using Lean with --trust=0 against hash-matched dependency artifacts from the earlier checked build. Their three binary hashes matched the earlier results. Checked the expanded counts and endpoints, imported them afresh and ran leanchecker separately on these three modules. This check reused dependency builds. It did not rebuild all dependencies through Lake from a clean machine.
3. Checked all 14 entries in the [axiom output](axioms.log) against the [record](axioms.json). The only axioms were propositional extensionality, classical choice and quotient soundness. No analytic input remains as a theorem parameter. The conditional application theorems are retained as intermediates.
4. Ran [Inventory](Inventory.lean) and [Replay](Replay.lean) on the 369-module dependency order. Replay starts with Mathlib and adds safe declarations through Lean's kernel. All 14 named targets were found in the resulting kernel environment. The two driver programs use Lean runtime APIs and are separate from the theorem imports.

| Check | Observed |
|---|---|
| [Declaration inventory](inventory.log) | 24,560 safe declarations, zero references to the 63 omitted compiler implementation helpers |
| [Kernel replay](replay.log) | 24,524 inserted declarations and 36 identical declarations, 369 modules |
| [Direct import](../Audit.lean) | 14 targets with the three standard axioms |

## Reproduction

From the repository root, first run the [build steps](../README.md#reproduce). Then run the commands below. The checker returns an error on any missing target, altered module order, source mismatch or unexpected axiom output. The inventory checks references to excluded implementations. Replay also fails on new axioms or a conflicting duplicate declaration.

~~~sh
python scripts/fetch.py --check
lake env python scripts/check.py
lake env lean --trust=0 -j2 -s65536 --run verification/Inventory.lean verification/modules.txt
lake env lean --trust=0 -j2 -s65536 --run verification/Replay.lean verification/modules.txt
~~~

Mathlib and Lean are the trusted baseline. The independent replay is scoped to the pinned project modules. The arithmetic events, normalizations and bounds are restated in [TwoPointAudit](../lean/TwoPointAudit.lean). The [constant proof](../lean/TwoPointConstant.lean) uses uniqueness of limits to identify both occurrences of the multiplier. These are formal checks. They do not establish historical priority or constitute human peer review.
