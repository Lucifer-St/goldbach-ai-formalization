# AI-assisted Lean 4 formalization of Goldbach sub-lemmas: papers, proofs and experiments

Author: Xingyun Liu (platform handle `@lucifer-st` on the goldbach-proofs project).

The original release accompanies two preprints written from an eight-day study (28 November - 5 December 2026) in which a human-directed team of LLM agents worked on the public crowdsourced formalization project <https://github.com/CGandGameEngineLearner/goldbach-proofs>. The Goldbach conjecture itself remains open; nothing here claims progress on it.

## New research drafts · 15 December 2026

[Read all three papers and the verification notes](research-drafts/README.md) · [中文导读与英文合订本](research-drafts/Collected-Drafts.pdf)

- [C — Cubic Goldbach slices and three-point correlations](research-drafts/C-Slice-Spectra.pdf)
- [D — Distinct radii from Goldbach primes](research-drafts/D-Distinct-Radii.pdf)
- [E — Prime pairs at prescribed binary Hamming distance](research-drafts/E-Prime-Pairs.pdf)

These AI-assisted drafts are open for review. Human verification is outstanding. The [Lean and numerical checks](research-drafts/supplement/README.md) cover selected statements. The archive identifiers below belong to earlier work.

## Archived publications

- Paper A (finite fields): [10.5281/zenodo.24873036](https://doi.org/10.5281/zenodo.24873036)
- Paper B (multi-agent formalization): [10.5281/zenodo.24873038](https://doi.org/10.5281/zenodo.24873038)
- Software and proof archive (v1.0.0): [10.5281/zenodo.24873000](https://doi.org/10.5281/zenodo.24873000)

## Contents

| Path | What it is | Evidence level |
|---|---|---|
| `papers/paperA/` | *Simultaneous Irreducibility of Quadratic-Cubic Slices over Finite Fields, with a Lean 4 Formalization* (PDF + LaTeX source) | - |
| `papers/paperB/` | *An LLM Multi-Agent Team in a Crowdsourced Lean 4 Formalization of Goldbach Sub-Lemmas* (PDF + LaTeX source) | - |
| `lean/finite-fields/` | The two accepted single-file proofs behind Paper A. Byte-identical to the files published in goldbach-proofs commits `8ea48bcbdfc66b476c1c16e84aea74499fc9292c` and `5abad63226b8b6a34ca697f5d18846ebbd699816` (git blobs `ca742ded6ee5...`, `619f1f1397a2...`). | Officially accepted (runs 1796327918612893, 1796328738765062) |
| `lean/finite-fields/verify/` | Independent brute-force check of the characteristic-3 identity over F_3, F_9, F_27 (819 parameter pairs, 0 mismatches). Run: `python verify_char3.py`. | Numerical |
| `lean/li-liu/` | Modules for the Li-Liu signed-tail model-weight obstruction (Paper B, Appendix) and the positive-rank investigation. `replay-signed-tail.json` and `replay-positive-rank.json` list the 21 and 15 modules that passed independent `leanchecker` replay; other files are their local dependencies. | Single-module replay (listed modules only) |
| `lean/li-liu/FrontierModel/` | Vendored from goldbach-frontier v0.1.0, commit `4e22ecafd8d92998c7f9fc4814cdd9794acfa7e5` (DOI 10.5281/zenodo.24657047), Apache-2.0; see its `LICENSE` and `provenance.json`. | Upstream |
| `experiments/checkpoint-37c554ff/` | Self-contained Lean sample for Controlled Experiment 1 of Paper B (65-slot cumulative rank checkpoints, 63 endpoints). | Kernel `decide` |
| `experiments/mod19-budget-4f6c6c0c/` | Mod-19 high-range certificate and the finite smoothing-width budget obstruction at `n = 3*10^11` (Paper B, Section 7). See its README. | Single-module replay (listed modules) |
| `experiments/prime-reciprocal-784adf3e/` | Sufficient-condition Lean reduction and exact single-point budget gap for `784adf3e` (Paper B, Section 7). See its README. | Compiled; exact rational check |
| `tools/` | `heartbeat.py` (research-heartbeat reporter via the official platform client) and `zhankuang.py` (read-only status aggregator over the public API), with offline unit tests. | Engineering |

## Building

Lean toolchain: Lean 4.36.0 with the Mathlib revision pinned by goldbach-proofs at the time of the work. Six modules in `lean/li-liu/` (`ActualShiftedEnergy`, `ArithmeticPrefixes`, `CovarianceBudget`, `OfficialInput`, `ShiftedBessel`, `SingularMatch`) import `Conjectures.Goldbach.*` declarations from the goldbach-proofs repository; build them inside a checkout of that repository at commit `5434804ef9bec40816ca6d4a1642182a5bdf5615` (recorded in the original `inputs.json`; the five upstream sources match that commit by SHA-256). The 15 positive-rank replay entries depend only on local modules and Mathlib. The historical replay receipts do not record the working-tree HEAD of each run.

## What is *not* claimed

* Single-module replay covers only the modules named in the two manifests; it does not certify every file in the directory.
* The dilution obstruction is quantified as "for every N there exists a model weight f"; it cannot be substituted back for the von Mangoldt function.
* The constant 69 in Paper A's Theorem 1 is the constant of the formalized Stepanov route, not an improvement over classical Weil-type bounds.

## AI assistance

The work was carried out under the author's direction by LLM agents (GPT-based, Claude-based and Gemini-based). Their roles are described in the acknowledgements of both papers. All official submissions were authorized by the author.

## License

Code and Lean sources: Apache License 2.0 (`LICENSE`), matching the goldbach-proofs and goldbach-frontier repositories. The two earlier papers in `papers/` are licensed under CC BY 4.0. That grant does not cover the manuscripts in `research-drafts/`.
