# Log-Free Agnostic Learning under Absolute Loss at the Optimal Fat-Shattering Scale

**Lean 4 formalization by Zhuo Cheng**

[Manuscript (PDF)](../proof.pdf) · [TeX at the reference commit](https://github.com/ChengZhuoCZ/pac-proof-archive/blob/0a446bfbd8fd7ea417fb97a5b02ab21603b14ef3/agnostic-learning-under-absolute-loss/proof.tex) · [Lean entry point](AbsolutePaper.lean) · [Verification results](verification/Results.txt)

The deterministic and randomized learners have the same risk bound on an arbitrary measurable input space. For $N=n+1$, $a=\gamma/2$ and $d=\mathrm{fat}_\gamma(\mathcal F)<\infty$, the probability of exceeding the following threshold is at most $\delta$.

$$
L_*+a+2C(R-a)_+\sqrt{d/N}+4R\sqrt{2\log(1/\delta)/N}.
$$

## Theorems and conventions

| Statement | Lean declaration |
| --- | --- |
| Deterministic and randomized risk bounds | [`deterministic_absolute_learning`, `randomized_absolute_learning`](AbsolutePaper/AbsoluteLearning.lean) |
| Sample size with $K_0=\max(8C^2,64)$ | [`deterministic_absolute_sample_size`, `randomized_absolute_sample_size`](AbsolutePaper/AbsoluteLearning.lean) |
| Finite-class lower bound with $c=1/32768$ | [`deterministic_label_sample_complexity_lower`](AbsolutePaper/LowerMain.lean) |
| Agreement of the positive-gap shattering definitions | [`familyShatters_iff_listFatShatters`](AbsolutePaper/LowerConvention.lean) |
| Fixed-design minimax value and endpoint equalities | [`bounded_minimax_value`, `endpoints_attain_width`](AbsolutePaper/EndpointMinimax.lean) |
| Lower bound for randomized leave-one-out rules | [`randomized_worstcase_ge_width`](AbsolutePaper/RandomizedMinimax.lean) |
| Width estimate at one scale | [`rademacher_width_single_scale`](AbsolutePaper/SingleScaleWidth.lean) |

The upper bounds require a nonempty class of measurable functions taking values in $[-R,R]$ and joint measurability of the empirical infimum for each sample length. [LabelDomain.lean](verification/LabelDomain.lean) checks that restricting this hypothesis to labels in the interval gives the same condition. The data law is on input–real pairs with labels in the interval almost surely. The finite dimension bound rules out a shattered list of $d+1$ distinct inputs at margin $a$. Neither learner takes the dimension, gap, accuracy or confidence as an input.

The randomized law includes independent training seeds and the original i.i.d. observations. [QueryCount.lean](verification/QueryCount.lean) expresses the prediction through $2N$ indexed empirical evaluations. The [dependency audit](verification/Audit.lean) follows the sample-size theorems to the risk bounds and the randomized risk bound to the training law.

The lower bound assumes $d\ge1$, $0<\gamma\le R$, $0<\varepsilon\le R/24$ and $0<\delta\le 1/16$. Uniform inputs with deterministic endpoint labels suffice for the proof. The learner may randomize and output a function outside the class. The separate limiting examples and the appendix's Borel counterexample are outside this verification.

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
