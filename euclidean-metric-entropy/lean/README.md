# Euclidean Metric Entropy at the Critical Fat-Shattering Scale

**Lean 4 formalization by Zhuo Cheng**

[Manuscript (PDF)](../proof.pdf) · [TeX at the reference commit](https://github.com/ChengZhuoCZ/pac-proof-archive/blob/0a446bfbd8fd7ea417fb97a5b02ab21603b14ef3/euclidean-metric-entropy/proof.tex) · [Lean entry point](CriticalEntropyFull.lean) · [Verification results](verification/Results.txt)

For every nonempty subset of the cube in positive dimension, a single universal constant bounds the covering entropy at radius $\gamma/2+\varepsilon$ for $0<\gamma\le 2$ and $0<\varepsilon<1$. The bound applies to open and closed balls with external centers. At gap one, the finite examples and the fixed measurable class both attain the matching lower bound with the manuscript's witness $c=1/(17e^{5/2})$.

## Theorems and conventions

| Statement | Lean declaration |
| --- | --- |
| Least covering numbers at the original radius | [`critical_cover_numbers`](CriticalEntropyFull.lean) |
| Zero-dimensional fat case | [`covers_one_of_fatDim_zero`](Definitions.lean) |
| Center counting in the positive-dimensional proof | [`CenterCount.center_counting`](CenterCountingMain.lean) |
| High-mass ball, integer cover and single-log bound | [`high_mass_at_critical_scale`, `integer_cover_at_critical_scale`, `single_log_upper`](CriticalEntropyFull.lean) |
| Geometric sum bounded by $17/L$ for $0<L\le 1$ | [`geometric_kernel`](BlockKernel.lean) |
| One finite family for all accuracies, with explicit $c$ | [`fixed_scale_finite_matching_at_paper_constant`](FiniteMatching.lean) |
| Entropy remainder of order $d$ | [`fixed_scale_entropy_remainder`](MatchingEntropy.lean) |
| Measurable threshold class on the product space | [`fixed_threshold_matching`](FixedThresholdMatching.lean) |
| Switching-chain covering number | [`closedCovers_least_chain`](Switching.lean) |
| Lower bound on the optimal closed-ball coefficient | [`Cstar_ge_two`](CriticalEntropyFull.lean) |

The main namespace is `CriticalEntropy`. The gap convention gives a margin of $\gamma/2$ on each side of the threshold. [NormalizedMetric.lean](verification/NormalizedMetric.lean) checks that the squared-sum inequalities agree with the normalized Euclidean distance. The finite lower bound is for every closed cover, and the upper bound supplies an open cover. The same set works simultaneously for all $0<\varepsilon<1$.

The proof of the geometric estimate counts the central term once. With $q=e^{-L/8}$ the two sums are bounded by $1/(1-q)$ and $q/(1-q)$. Their sum is at most $1+16/L\le 17/L$. [Audit.lean](verification/Audit.lean) checks that both matching bounds use this estimate and that the upper bound uses the proved center-counting theorem.

The result for the supremum is $C_*\ge 2$. Its exact value remains open in the manuscript. The scope here is the results listed above. The separate discussion of subcritical radii in the manuscript is outside this verification.

## Reproduce the checks

Start in this directory in a fresh checkout with Git, Python 3 and Lean 4.19.0. The [manifest](lake-manifest.json) pins Mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and fixes all transitive packages. Keep this file unchanged.

```sh
lake exe cache get
python3 verification/verify.py
```

If the native cache executable fails to launch on macOS, use the same cache source through Lean's interpreter.

```sh
lake build cache
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
python3 verification/verify.py
```

The verifier checks [file hashes](SHA256SUMS), builds the project, verifies the dependency revisions and runs the extra Lean checks. [Audit.lean](verification/Audit.lean) inspects every safe declaration in the [project modules](verification/Modules.txt) using Lean's transitive axiom collector. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Compiler-generated unsafe auxiliary records are counted separately. Any such axiom reached from a proof fails the check.

The recorded build started with empty project output and a cache for upstream dependencies. The [results](verification/Results.txt) include UTC build times, linter warnings and named dependency checks. The verification files are separate from the manuscript's Lean modules.
