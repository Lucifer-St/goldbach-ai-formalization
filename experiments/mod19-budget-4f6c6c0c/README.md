# Mod-19 branch of `4f6c6c0c`: high-range certificate and smoothing-width budget obstruction

Reproduction files for the discussion post "[Negative Result] Mod-19 explicit-formula budget overspend across integer smoothing widths 2-64 at n = 3x10^11" and for Section 7 of Paper B ([10.5281/zenodo.24873038](https://doi.org/10.5281/zenodo.24873038)).

| File | Main declaration | Evidence |
|---|---|---|
| `RemainingBudget.lean` | `FourFCheck.q19_box_at_300b`: for every integer smoothing width `2 <= c <= 64`, the fixed budget formula `book` exceeds `allowed(3*10^11)` by at least `2.61` units of `sqrt n`, even with the low-zero cost set to zero | Compiled; independent `leanchecker` replay, `RemainingBudget-replay.json` |
| `CertifiedNineteen.lean` | `ModNineteenCertified.reserved`: for every `a` coprime to 19 and every integer `595*10^9 <= n <= 10^12`, `abs(psi(n;19,a) - n/18) + 0.07*sqrt n <= n/(840*log n)` | Compiled; replay 12.95 s, `CertifiedNineteen-replay.json` |
| `WideSmoothing.lean` | `Conjectures.Goldbach.GmUnsmoothPsiApAux.WideFourF.part2_norm_error_bound` (hypothesis `GRHHyp`, width `2 <= c <= 64`) | Compiled; replay, `WideSmoothing-replay.json` |
| `cold/ColdNineteen.lean` | Single-file version of the certified range, 323,087 bytes | Compile 221.44 s, replay 43.23 s, `cold/receipt.json` |

The other `.lean` files are the local import closure of the modules above. `PublishedChecker20`, `PublishedRouteCore`, `PublishedTailCore` and `PublishedZetaCore` are selections from proofs published in goldbach-proofs (Apache-2.0); each file names its source task in a header comment.

## Scope

The obstruction is a finite certificate. It covers integer widths `2 <= c <= 64` and this one budget formula at one point. It does not exclude a different explicit formula, a tighter `chiTermBox19` constant or non-integer widths.

## Building

Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. External imports (`Main`, `Conjectures.Goldbach.GmUnsmoothPsiAp`, `Conjectures.Cuts.Taskdda15d2a3c0302f0daf61302`) come from a checkout of goldbach-proofs at commit `8e6c0d39737bec8b41280a9b2c2b729de85cee1e`; build that repository first, then compile the files here in import order with its build directories and this directory on `LEAN_PATH`. The replay receipts record the source SHA-256 of each module; the sources in this directory match them.
