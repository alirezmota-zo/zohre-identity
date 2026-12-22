# Pointwise smoothing and dyadic moments of Voros coefficients

Ali Reza Motavalli · Independent researcher · v1 · 22 December 2026

An unconditional three-term asymptotic, sharp dyadic moment bounds under RH and a sparse sampling theorem. Convergence of the original two-term average remains open.

[Paper and supplement on Zenodo](https://doi.org/10.5281/zenodo.25544700) · [Repository directory](https://github.com/alirezmota-zo/zohre-identity/tree/main/papers/zero-spectrum/smoothing) · [Internal proof audit](AUDIT.md) · [LaTeX source](smoothing.tex)

## Reproduction

Compile the single source file with `tectonic smoothing.tex` or run XeLaTeX until the references settle.

The standard-library checks require Python 3.10 or later with assertions enabled.

    python3 check.py
    python3 ordinates.py
    python3 sampling.py

The first script checks finite rational identities and first-frequency interference. The second compares the rounded ordinates with the [LMFDB list](https://www.lmfdb.org/zeros/zeta/list?N=1&limit=15) saved in zeros.txt. See [data reliability](https://www.lmfdb.org/zeros/zeta/Reliability). The third verifies the exponents, a related Fourier multiplier, the zero-strip iteration, and finite product comparisons. Individual failed inequalities in its table are compatible with an eventual bound.

To reproduce the numerical table, use a virtual environment and run

    python3 -m pip install -r requirements.txt
    python3 check.py --numerical

The complete run is in check.txt. See ordinates.txt and sampling.txt for the other outputs. The last digits of floating-point diagnostics may depend on the platform.

## Status

This is an unrefereed preprint. The author posed the research questions. OpenAI Codex developed the arguments, drafted the manuscript, wrote code and assisted with the internal review. The finite checks do not certify the analytic proofs. No formal verification or claim of priority is made.

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
