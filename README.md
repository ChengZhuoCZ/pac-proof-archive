# PAC Proof Archive

Zhuo Cheng formalized the main results of both manuscripts in **Lean 4**. Each project includes source code, pinned dependencies, verification results and instructions for reproducing the checks.

| Manuscript | Main results | Files |
|---|---|---|
| Euclidean Metric Entropy at the Critical Fat-Shattering Scale | A dimension-free single-logarithm covering bound at radius γ/2 + ε for open and closed balls, with a matching-order lower bound at γ = 1. The proof gives $C_* \ge 2$ for the optimal universal coefficient and leaves its exact value undetermined. | [Lean 4 proofs](euclidean-metric-entropy/lean/) · [PDF](euclidean-metric-entropy/proof.pdf) · [TeX](euclidean-metric-entropy/proof.tex) |
| Log-Free Agnostic Learning under Absolute Loss at the Optimal Fat-Shattering Scale | Log-free sample bounds for deterministic and randomized learners at excess loss γ/2 + ε under a joint measurability assumption, an exact fixed-design leave-one-out minimax identity and a worst-case lower bound in the stated parameter range. | [Lean 4 proofs](agnostic-learning-under-absolute-loss/lean/) · [PDF](agnostic-learning-under-absolute-loss/proof.pdf) · [TeX](agnostic-learning-under-absolute-loss/proof.tex) |

The problem statements motivating these two results can be found in [Alon–Hanneke–Moran–Waknine, §2.2.2](https://arxiv.org/html/2610.24336v1#S2.SS2.SSS2) and [Aiyer et al., Theorem 1 and the question following it](https://arxiv.org/html/2605.13684v2#S1), respectively. See each proof for attribution and prior ingredients.

## Lean 4 verification

Both projects use Lean 4.19.0. The [verified source snapshot](https://github.com/ChengZhuoCZ/pac-proof-archive/commit/6dee86c2607026745c1ac846135906076319829a) was published on 2026-12-18 at 16:25:09 UTC. The checks found only `propext`, `Classical.choice` and `Quot.sound` in the transitive axiom dependencies.

- **Euclidean metric entropy** — [Proof entry point](euclidean-metric-entropy/lean/CriticalEntropyFull.lean) · [Verification results](euclidean-metric-entropy/lean/verification/Results.txt)
- **Agnostic learning under absolute loss** — [Proof entry point](agnostic-learning-under-absolute-loss/lean/AbsolutePaper.lean) · [Verification results](agnostic-learning-under-absolute-loss/lean/verification/Results.txt)

## Manuscript versions and timestamps

- The v1 proof-only snapshots retain the statements, assumptions, proofs, proof appendices and bibliographies. They omit introductory background and experiments. The [title and path update](https://github.com/ChengZhuoCZ/pac-proof-archive/commit/0a446bfbd8fd7ea417fb97a5b02ab21603b14ef3) preserved the manuscript files byte for byte.
- Prepared: **2026-12-18T10:20:09Z** (UTC), **2026-12-18T18:20:09+08:00** (Beijing time).
- First published on GitHub: **2026-12-18T10:24:52Z** (UTC), **2026-12-18T18:24:52+08:00** (Beijing time), as recorded by the [first proof deposit](https://github.com/ChengZhuoCZ/pac-proof-archive/commit/68ebd36ee1f371f7a8073b48e57275e6f5212ae1). This is a publication record, not the date the results were proved.
- Cite the permanent GitHub commit URL to identify the exact archived version.
- Verify the file bytes from the repository root with `sha256sum -c SHA256SUMS`.

## Build the manuscripts

Run `pdflatex -interaction=nonstopmode -halt-on-error proof.tex` twice from each paper's directory. The TeX sources include their bibliographies and do not require external figures or experiment files. The original authorship and corresponding-author information are unchanged.
