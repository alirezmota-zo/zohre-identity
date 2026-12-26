# Limits of pair-correlation estimates for consecutive Voros coefficients

Ali Reza Motavalli · Independent researcher · Revised 26 December 2026

Two comparison spectra satisfy strong pair estimates while the scaled Voros error fails to tend to zero. A separate displacement theorem and a sufficient test identify the scope of the obstruction. The question for zeta remains open.

[Paper](limits.pdf) · [Repository directory](https://github.com/alirezmota-zo/zohre-identity/tree/main/papers/zero-spectrum/limits) · [Internal proof audit](AUDIT.md) · [LaTeX source](limits.tex)

## Reproduction

Compile the single source file with `tectonic limits.tex` or run XeLaTeX until the references settle.

Use Python 3.10 or later with assertions enabled. Both scripts use the standard library.

    python3 check.py
    python3 determinant.py

Compare the outputs with check.txt and determinant.txt. The first script tests the compact kernel and multiplier, group moments, secondary marks and single-pair derivatives. The second uses exact rational Laurent coefficients in a three-point circular ensemble. The two floating-point discrepancies may depend on the platform. The scripts do not sample the infinite lists.

The proof for the two comparison spectra is contained in Sections 4–6. The application to the actual Riemann zeros also uses Theorems 5.1 and 8.1 of the [companion paper](https://github.com/alirezmota-zo/zohre-identity/blob/df784f4d9213f68562272ef65774986aba4e3128/papers/zero-spectrum/smoothing/smoothing.pdf).

## Status

This is an unrefereed preprint. The author posed the research questions. OpenAI Codex developed the arguments, drafted the manuscript, wrote code and assisted with the internal review. The finite checks do not certify the analytic proofs. No formal verification or claim of priority is made.

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
