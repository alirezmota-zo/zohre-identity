# Consecutive Voros coefficients and the Riemann zeros

Ali Reza Motavalli · Independent researcher · v1 · 22 December 2026

A mean-square version of the second prediction of Voros under RH, a converse from convergence of the weighted series, and local recovery of the extremal real part from consecutive differences. Pointwise convergence remains open.

[Paper](voros.pdf) · [DOI 10.5281/zenodo.25522639](https://doi.org/10.5281/zenodo.25522639) · [Repository directory](https://github.com/alirezmota-zo/zohre-identity/tree/main/papers/zero-spectrum/consecutive) · [Internal mathematical audit](AUDIT.md) · [Recorded output](avgtest.txt)

## Reproduction

Build the article with `tectonic voros.tex` or run XeLaTeX until the references settle. The manuscript is self-contained as a LaTeX source file.

For the exact tests, run `python3 avgtest.py --exact` with the standard library. For the numerical tests as well, install `mpmath` with `python3 -m pip install -r requirements.txt` in a virtual environment and run `python3 avgtest.py`. Compare the output with `avgtest.txt`. Finite checks do not certify the analytic proofs.

## Status

This is an unrefereed preprint. The author posed the research question. OpenAI Codex developed the arguments, drafted the manuscript, wrote the code and assisted with the internal review. The paper makes no claim of formal verification, priority or an independent proof of RH.

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
