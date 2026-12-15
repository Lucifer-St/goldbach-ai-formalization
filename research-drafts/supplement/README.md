# Computational supplement for three research drafts

The letters C, D and E name the manuscripts in this collection. Each article has a separate bibliography. No numerical table is a premise for the asymptotic results.

## Finite checks

From this directory run `python verify.py` or select a subset, for example `python verify.py C E`. The archived run uses Python 3.10.6, NumPy 1.23.5 and Node.js 26.2.0. Use a normal Python interpreter with assertions enabled. The scripts read local inputs only. No field algebra packages are needed.

| Directory | Program and comparison file | What is checked |
| --- | --- | --- |
| C | `verify_slice_spectrum.py` → `slices.txt` | Constructs fields in a polynomial basis. Deletes constant terms that yield roots and checks individual slice counts, multiplicities and totals against character sums. |
| C | `char3-twingold-covariance-check.js` → `translations.txt` | Independent implementation of root enumeration, fixed-coefficient moments, translated joint counts and a separate test for the earlier target with zero quadratic coefficient. |
| C | `check_class_and_triples.py` → `triples.txt` | Counts reduced definite forms, including imprimitive ones. Compares the class counts against character sums. Evaluates triple averages using the total identity, then checks both branches of the formula. Also checks injectivity on occurring pairs at each available generic branch. A zero in an output column means that family was not run at that field size. |
| D | residue_check.py → residue_check.csv | Separates the coordinates coming from a prime 3 and checks the residue conditions and the change in loss. |
| E | weighted_check.py → weighted_check.csv | Logarithmically weighted XOR correlations and finite denominator sums by cyclic Fourier transform. Rounded to seven decimal places. The comparison is numerical only. |
| D | `radii.py` → `radii.csv` | Counts ordered and unordered radii separately. Compares the energy formula with the ordered second moment, checks the bounds for the loss and the midpoint correction. |
| D | `r5-verify-circle-spectrum.py` → `predecessors.txt` | Earlier check at centre 1, plus an abstract symmetric example that does not assert anything about actual primes. |
| E | `local_class.py` → `local_class.csv` | Compares the exact ratio for words avoiding one residue with a two-residue recurrence for dimensions through 128. Direct checks through dimension eight. |
| E | `odd_moduli.py` → `odd_moduli.csv` | Computes the fourth-power sum through odd denominator 511 by exact rational arithmetic and rounds down. |
| E | `hamming.py` → `counts.csv` | Computes all binary mask correlations by the integer Walsh transform. Checks direct enumeration up through 12 free bits. Counts are exact and the normalized column is rounded to eight decimal places. |

For C the first four fields use all targets. At orders 243 and 729 the slice check uses selected linear coefficients, with all constant terms for each. The class-number check uses every field parameter through order 729. For D a row records one choice of target and centre. For E the common low bit is suppressed, so an input of dimension k means odd primes below 2^(k+1).

## Lean fragments

The [module check record](module-checks.json) lists SHA-256 digests of the selected sources, exit codes, running times, counts of diagnostics marked as warnings, and the output of the included axiom queries. It describes this local run. A zero count of axiom queries for a module means that the source did not print such a report. Timing includes cold filesystem reads and should not be used as a benchmark.

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The included sources import existing dependencies. The supplement does not ship Mathlib, the Lean toolchain or the community repository. In a prepared environment with the pinned Lean bin directory first on PATH and compiled dependencies on LEAN_PATH, run `python replay.py C E`. The driver compiles in an empty temporary folder and invokes `leanchecker` separately for each module. It reports source hashes. The upstream imports remain dependencies. Do not infer a full rebuild of those imports from this check.

D additionally uses the [public formalization repository](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/6f108936f8b64e2a4560ee3781f324e1797b1398/lean) at the linked revision. In a prepared checkout, run the following from its Lean project directory. Replace the final path with the absolute path to this supplement.

```sh
lake build Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreSix Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.WidthSum Conjectures.Goldbach.EstermannAlmostAllPolylog
lake env python /path/to/supplement/replay.py D
```

- **C**. The earlier files cover the count, the total identity and the vertical two-point law. FqtTranslations, FqtThird, FqtSupport and FqtMultiplicities extend this to the relative and unordered spectra, two-point independence, three-point moments in both cases, failure of joint independence, the exact support for q at least nine, and the two parity tables of multiplicities. The statements use scaled integer sums. In particular the table uses tests of six times the slice size. The class counts, the reconstruction and limiting distribution claims still require the paper arguments.
- **D**. The three earlier files supply the six-test approach and an almost-all threshold. Six additional Radius modules extend the loss bound to all centres and prove the simultaneous leading terms with relative error at most 5 × 10^14 / log(2N)^(3/4) off the stated exceptional set. This is weaker than the eight-test rate. The singular factors and the lower bound on the loss are not verified.
- **E**. ExactShell proves the weighted spectrum, the recurrence and the constant-level limit. LongMiddle uses duality and the recurrence to prove the kernel bound at all distances. ShortMiddle adds the refined bound and its sum under second-moment and mass hypotheses. SpectralCutoff uses abstract orbit and projection hypotheses. FourthShell proves an explicit lower comparison at distance four and a conditional result for the unweighted count. Its three limits for a test function h are E[h] → 0, E[h²] → 1/2 and E[h T²f] → −1/8. Here f has logarithmic prime weights. Proving these for the cosine test is outside this Lean file. The manuscript also gives a proof using a density-normalized indicator. Neither the full analytic estimates nor the prime-pair asymptotic are formalized.

The original ten modules retain their earlier compilation and replay records. Each additional module was separately compiled and replayed with the previous dependencies available. The check record is tied to the source bytes. The axiom lines refer to the declarations queried, not to a global audit of the import tree.


## Provenance

The initial finite-field and predecessor checks, the initial ten Lean modules and their original auxiliary drivers were assembled in the Haruka research workflow. The class-number and three-point checks, the translated-radius checks, the integer prime-mask check, the two additional modular checks, the additional Lean modules and the collection drivers were prepared with OpenAI Codex. The embedded earlier [characteristic-three theorem](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5abad63226b8b6a34ca697f5d18846ebbd699816/lean/Conjectures/Goldbach/BlueChar3CubicGoldbachSecondaryTerm.lean) is from the public project. The direction and density adaptations credit their upstream contributors in the D source headers. Preserve these headers and the accompanying Apache 2.0 texts in C and D. The inclusion of upstream licenses does not assign a license to the manuscripts.

The additional two checks were written in Codex after an independent AI-assisted comparison. The weighted program tests small cubes by direct enumeration, then uses mask correlations. The finite denominator computation uses the real Fourier transform of the uniform distribution on the doubling orbit of 1. For an odd denominator r, conjugate unit frequencies contribute equal real parts. Neither computation bounds an infinite tail.
