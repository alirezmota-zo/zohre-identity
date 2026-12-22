# Triangle products and the Riemann zeros

Ali Reza Motavalli · 22 December 2026 · Preprints v1

The author posed the research question. OpenAI’s Codex developed the arguments, drafted the manuscripts, wrote code and assisted with the checks. These preprints have not been peer reviewed. None gives an independent proof of the Riemann hypothesis. The [audit of the first two papers](AUDIT.md) describes the reasoning checked, corrections made and remaining limitations.

## Pointwise smoothing and dyadic moments of Voros coefficients

[Paper](smoothing/smoothing.pdf) · [DOI 10.5281/zenodo.25544700](https://doi.org/10.5281/zenodo.25544700) · [LaTeX](smoothing/smoothing.tex) · [Audit](smoothing/AUDIT.md) · [Verification](smoothing/README.md)

An unconditional three-term asymptotic, sharp dyadic moment bounds under RH and a sparse sampling theorem. Convergence of the original two-term average remains open.

## Limits of pair-correlation estimates for consecutive Voros coefficients

[Paper](limits/limits.pdf) · [DOI 10.5281/zenodo.25544734](https://doi.org/10.5281/zenodo.25544734) · [LaTeX](limits/limits.tex) · [Audit](limits/AUDIT.md) · [Verification](limits/README.md)

Two comparison spectra satisfy strong pair estimates while the scaled Voros error fails to tend to zero. A separate displacement theorem and a sufficient test identify the scope of the obstruction. The question for zeta remains open.

## Consecutive Voros coefficients and the Riemann zeros

[Paper](consecutive/voros.pdf) · [DOI 10.5281/zenodo.25522639](https://doi.org/10.5281/zenodo.25522639) · [LaTeX](consecutive/voros.tex) · [Audit](consecutive/AUDIT.md) · [Verification](consecutive/README.md)

A mean-square version of the second prediction of Voros under RH, a converse from convergence of the weighted series, and local recovery of the extremal real part from consecutive differences. Pointwise convergence remains open.

## Small values of rational Bernoulli products and the Riemann zeros

[Paper](bernoulli/bernoulli.pdf) · [DOI 10.5281/zenodo.25522672](https://doi.org/10.5281/zenodo.25522672) · [LaTeX](bernoulli/bernoulli.tex) · [Audit](bernoulli/AUDIT.md) · [Verification](bernoulli/README.md)

A typical exponent for the distance from one of rational Bernoulli products at square indices, with exceptions of finite reciprocal sum. A sparse criterion for RH requires both rational comparisons.

## The minimum of the Voros coefficients

[Paper](minimum/minimum.pdf) · [DOI 10.5281/zenodo.25512291](https://doi.org/10.5281/zenodo.25512291) · [Audit](minimum/AUDIT.md) · [Verification](minimum/README.md)

The minimum theorem draws on the two arithmetic results cited in Section 5. The spectral criterion in Sections 6 and 7 is independent of those results. The appendix gives a separate proof of positivity through index $10^{59}$.

## Main paper

[Read the paper](spectrum.pdf) · [LaTeX](spectrum.tex) · [DOI 10.5281/zenodo.25511689](https://doi.org/10.5281/zenodo.25511689)

Section numbers below refer to the preprint.

* Section 2 defines the rational sequence for the 20–21–29 triangle. Sections 7 to 9 prove the reconstruction, growth and multiplicity formulas.
* Sections 3 to 6 and 10 prove the proposed implication from RH to positivity for all indices of the Voros sequence. Section 6 also uses the Platt–Trudgian verification through height 3 × 10^12 for the unconditional finite result. Section 9 proves the converse and the mean-square test.
* The paper uses the indexing of equations (35) and (36) of [Voros](https://arxiv.org/abs/1703.02844). Section 3.4 of that preprint is the source of the all-index question. The classical Keiper–Li coefficients are a different sequence.

## Running the checks

Use Python 3.9 or later. From this directory run

    python3 positivity.py

This is the integer interval certificate used in Section 10. It needs only the standard library. The program uses no zero list, tests each index from 1 through 512 and raises an exception if an interval fails. The recorded run is positivity.txt. The analytic estimates for later indices require reading the proofs. The program does not iterate to 10^30.

A second calculation uses the standard library and an independent formula for every coefficient. It compares intervals with the integer certificate. Its output is crosscheck.txt.

    python3 crosscheck.py

The optional diagnostic needs mpmath (tested with 1.4.1). Run without Python optimisation so that assertions remain enabled.

    python3 check.py

The output is check.txt. It checks finite matrix identities over rational numbers, compares exact rational inputs with high-precision evaluations at four indices, then checks numerical inversion through order 256. It does not certify analytic continuation or the zero asymptotics. Allow extra precision when changing the order because the residue weights grow rapidly.

## Companion note

[Read the companion](ambiguity.pdf) · [LaTeX](ambiguity.tex) · [DOI 10.5281/zenodo.25511769](https://doi.org/10.5281/zenodo.25511769)

Its independent notation uses the Fourier variable, so critical-line zeros are real. It concerns ambiguity among symmetric entire functions. The counterexample at the actual Riemann Xi function assumes RH. The abstract nonuniqueness example in Section 7.1 does not. Neither example supplies a second Riemann zeta function.

## Typesetting

Both sources compile independently with Tectonic. The PDFs and example output files are included so the arguments and checks can be reviewed offline.

    tectonic spectrum.tex
    tectonic ambiguity.tex
