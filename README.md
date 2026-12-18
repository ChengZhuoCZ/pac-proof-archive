# PAC Proof Archive

Proof-only snapshots of two independent manuscripts. The introductions' background and the experimental sections are omitted. The theorem statements, assumptions, proofs, proof appendices, and bibliographies are retained.

| Snapshot | Result | Files |
|---|---|---|
| Euclidean Metric Entropy at the Critical Fat-Shattering Scale | A dimension-free single-logarithm covering bound at the original radius γ/2 + ε; a matching-order lower bound at γ = 1; and C* ≥ 2 for the optimal universal coefficient. The exact value of C* is not established. | [PDF](euclidean-metric-entropy/proof.pdf) · [TeX](euclidean-metric-entropy/proof.tex) |
| Log-Free Agnostic Learning under Absolute Loss at the Optimal Fat-Shattering Scale | A log-free agnostic sample bound at excess loss γ/2 + ε, with a joint measurability assumption; an exact fixed-design leave-one-out minimax identity; and a worst-case lower bound in the stated parameter range. | [PDF](agnostic-learning-under-absolute-loss/proof.pdf) · [TeX](agnostic-learning-under-absolute-loss/proof.tex) |

The problem statements motivating these two results can be found in [Alon–Hanneke–Moran–Waknine, §2.2.2](https://arxiv.org/html/2610.24336v1#S2.SS2.SSS2) and [Aiyer et al., Theorem 1 and the question following it](https://arxiv.org/html/2605.13684v2#S1), respectively. See each proof for attribution and prior ingredients.

## Version and timestamp

- Snapshot: v1 (proof-only). This revision updates the titles and paths only; the proof files are byte-for-byte unchanged.
- Prepared: **2026-12-18T10:20:09Z** (UTC), **2026-12-18T18:20:09+08:00** (Beijing time).
- First published on GitHub: **2026-12-18T10:24:52Z** (UTC), **2026-12-18T18:24:52+08:00** (Beijing time), as recorded by the [first proof deposit](https://github.com/ChengZhuoCZ/pac-proof-archive/commit/68ebd36ee1f371f7a8073b48e57275e6f5212ae1). This is a publication record, not the date the results were proved.
- Cite the permanent GitHub commit URL to identify the exact archived version.
- Verify the file bytes from the repository root with `sha256sum -c SHA256SUMS`.

## Build

Run `pdflatex -interaction=nonstopmode -halt-on-error proof.tex` twice from each paper's directory. The TeX sources include their bibliographies and do not require external figures or experiment files. Authorship follows the source manuscripts; no author or corresponding author has been added or changed in this snapshot.
