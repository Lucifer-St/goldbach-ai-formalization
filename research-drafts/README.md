# Three research drafts in number theory

**Xingyun Liu · 15 December 2026 · Open for review**

These are AI-assisted research drafts. Independent human verification of the arguments, references and novelty is outstanding. None of these three manuscripts has been accepted by a journal. The proofs and computations below address specific questions about polynomial decompositions, radii and prime pairs. The binary Goldbach conjecture remains open.

[Read the collection with a Chinese guide (PDF, 38 pages)](Collected-Drafts.pdf) · [Run the checks](supplement/README.md) · [Source hashes](SHA256SUMS)

| Paper | Manuscript | Selected results and limits |
| --- | --- | --- |
| C · Slice spectra and three-point correlations for a cubic Goldbach family in characteristic three | [PDF](C-Slice-Spectra.pdf) · [LaTeX](C-Slice-Spectra.tex) · [Lean](supplement/C/lean) | Slice multiplicities and two branches of the third centered moment. The earlier total identity is credited to [Paper A](https://doi.org/10.5281/zenodo.24873036). |
| D · Distinct radii and repeated sums of squares from Goldbach primes | [PDF](D-Distinct-Radii.pdf) · [LaTeX](D-Distinct-Radii.tex) · [Lean](supplement/D/lean) | The loss counts missing distinct radii beyond coordinate exchange. Its lower bound allows exceptional even integers. The formalized leading term has a weaker error estimate. |
| E · Prime pairs at prescribed binary Hamming distance | [PDF](E-Prime-Pairs.pdf) · [LaTeX](E-Prime-Pairs.tex) · [Lean](supplement/E/lean) | The interior asymptotic requires both the distance and its complement to grow. For fixed distances, the bounds allow a nonzero residual. The full prime-pair asymptotic is not formalized. |

## Reading the evidence

The [module record](supplement/module-checks.json) identifies the 25 source files compiled and replayed with Lean 4.36.0 and the dependencies used. Individual declarations have different scopes. The ten finite checks are examples and consistency tests. Neither type of check certifies any of the three papers in full.

Each article describes the roles of the Haruka workflow, OpenAI Codex and additional AI reviewers. The published drafts preserve the review status and author line of the dated manuscripts. Cite the particular manuscript title and the Git commit for this version. The DOIs for the earlier papers and software do not identify this collection.

## Rebuild

Each source is independent. References are embedded and no external graphics or bibliography files are needed. In a writable copy, run the following commands with a current TeX Live installation including AMS classes, Latin Modern, geometry, microtype, booktabs, mathtools and hyperref. Substitute either of the other names as needed.

```sh
pdflatex -no-shell-escape -halt-on-error C-Slice-Spectra.tex
pdflatex -no-shell-escape -halt-on-error C-Slice-Spectra.tex
pdflatex -no-shell-escape -halt-on-error C-Slice-Spectra.tex
```

## Questions for an independent referee

- **C, Sections 3 and 5.** Check the splitting of the ordinary elliptic-curve classes by rational two-torsion, including the unweighted class-number convention. Verify the exceptional line in the third Fourier moment and the coincident values at order three.
- **D, Sections 4 and 5.** Check the uniform passage from eight prime weights to a sifted model with an arbitrary bounded weight in the target variable. Check also that intersecting reflections incur six distinct pairs of tests. The almost-all leading term in Section 3 is independent of this lower-bound argument.
- **E, Sections 4–7.** Check the simultaneous sum over all dyadic translates, the entropy count for sparse binary blocks and the order of limits in the spectral cutoff. No uniform threshold in the growing distance parameter is claimed.

## Scope of permissions

The CC BY 4.0 notice for the earlier papers in the separate papers directory does not extend to these draft manuscripts, their LaTeX sources or the reader edition. The repository's software license and the notices in the supplied code remain in place.
