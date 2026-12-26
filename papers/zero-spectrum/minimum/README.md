# The minimum of the Voros coefficients

Ali Reza Motavalli · Independent researcher · Revised 26 December 2026

The author posed the question. OpenAI’s Codex developed the arguments, wrote the draft and code and assisted with the checks. See the [mathematical audit](AUDIT.md). These results have not been peer reviewed or formally verified.

## What is proved and what is imported

* The proposed minimum theorem uses the two external arithmetic results identified in Section 5, taken from the shortened formal development of the Alpöge proof. The argument for each index permits a band of positive width up to a finite height. Across all indices these restrictions already force RH. This is a deduction from existing work.
* Sections 2 through 4 and 6 through 7 can be read without the new arithmetic results. They include the lower bound for consecutive sums, the criterion involving the difference of two consecutive terms, and the converse by interpolation.
* The appendix establishes a finite result through coefficient index 10^59 with no all-height location theorem. It uses the published height verification through 3 × 10^12, the Hasanalizade–Shen–Wong zero count and Chourasiya–Simonič’s explicit density preprint.
* The arithmetic theorem statements were checked in [the shortened source](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh). See [the MIT verification report](https://math.mit.edu/~drew/shortgrh/). The full Lean project was not recompiled for this preprint.

## Reproduction

The PDF is distributed as minimum.pdf. Compile [minimum.tex](minimum.tex) with Tectonic.

Run the exact numerical inequality checks with the Python standard library.

    python3 verify_phase_transfer.py
    python3 check_interpolation.py

The optional comparison tests 15 artificial endpoints at 90 decimal digits using mpmath, tested with version 1.4.1. It checks the conversion from finite residue sums to phase integrals and prints five sample coefficients. It does not test or generate Riemann zeros.

    python3 check_phase.py

The three recorded outputs have the same base names as their scripts. The checks cover numerical details. The analytic arguments require mathematical review.
