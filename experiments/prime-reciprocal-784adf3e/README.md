# `784adf3e`: sufficient condition and single-point budget gap

Reproduction files for the discussion post "[Negative Result] Single-point budget gap (> 2.53257) for 784adf3e using fixed lambda = 2,500,001 and 10,142 certified zeros" and for Section 7 of Paper B ([10.5281/zenodo.24873038](https://doi.org/10.5281/zenodo.24873038)).

| File | Content | Evidence |
|---|---|---|
| `Pilot784.lean` | `MertensGrid.Abel.Pilot784.margin`: a uniform one-sided bound `x - psi(x) <= c*sqrt x` on the whole interval gives an extra `(2.91147 - c)/(sqrt x * log x)` over the target lower bound, so `c = 2.9` suffices | Compiled in 6.125 s, three standard axioms; not independently replayed. `lean-receipt.json` |
| `endpoint_probe.py` | Exact rational budget at `x = 1.21*10^12` with the fixed `lambda = 2,500,001` formula of `647b6b0f` and the 10,142 certified positive zero boxes of `7beeddf2` | `endpoint-receipt.json`: normalized excess at least `30644157919279293/12099989000000000 > 2.53257` |
| `public-sources.json` | Pinned URLs and SHA-256 of the published modules used | - |
| `cad899/` | Local import closure of `Pilot784.lean` | - |

Run `python endpoint_probe.py` (downloads the pinned source and checks its hash) or `python endpoint_probe.py path/to/goldbach-proofs`. Only the input lookup was changed for publication; rerunning it reproduces `endpoint-receipt.json` byte for byte. In `lean-receipt.json`, host paths were replaced by `<work>/` and `<cache>/` placeholders.

## Scope

The gap is numerical evidence at one test point, for one fixed `lambda`, one one-sided formula and this zero table. A different `lambda`, a taller zero table or a future verified one-sided `psi` bound above `10^12` are outside it. The Lean result is a sufficient condition only; the one-sided bound on the full range still has to be supplied.

## Building

Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, inside a build of goldbach-proofs at commit `8e6c0d39737bec8b41280a9b2c2b729de85cee1e` (provides `Main`, `Conjectures.Goldbach.MertensAbelBridge`, `Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae`, `Conjectures.Cuts.Refute381823bab84c203ff962aeb2`), with this directory on `LEAN_PATH`.
