# Small values of rational Bernoulli products and the Riemann zeros

Ali Reza Motavalli · Independent researcher · Revised 27 December 2026

A typical exponent for the distance from one of rational Bernoulli products at square indices, with exceptions of finite reciprocal sum. A sparse criterion for RH requires both rational comparisons.

[Paper](bernoulli.pdf) · [Repository directory](https://github.com/alirezmota-zo/zohre-identity/tree/main/papers/zero-spectrum/bernoulli) · [Historical internal audit of v1, 22 December 2026](AUDIT.md) · [Recorded output](check.txt)

## Related criteria and proof scope

[Voros, §2.1, (32), (36)–(37)](https://arxiv.org/pdf/1703.02844v3#page=11) uses weighted differences of the logarithm of the completed zeta function. [Flajolet and Vepstas, (1)–(2) and Theorem 1](https://arxiv.org/pdf/math/0611332v2#page=1) study pole-subtracted zeta. Their [Theorem 3 and (51)](https://arxiv.org/pdf/math/0611332v2#page=14) give an RH criterion for binomial differences of reciprocal zeta values. The paper uses ordinary binomial differences of log ξ(2k+2) at square orders. Its sparse tests require both rational comparisons. The lower comparison alone must hold eventually for the one-sided criterion.

The [Lean supplement](../../../formal/2026-12-27/bernoulli/README.md) derives a single exceptional set of finite reciprocal sum and both logarithmic limits in Theorem 1.1 from upper and exceptional-count estimates for two sequences. The estimates for the Bernoulli products, the stronger bound in the attained case and the equivalences in Theorem 1.2 are written proofs.

## Reproduction

Build the article with `tectonic bernoulli.tex` or run XeLaTeX until the references settle. The manuscript is self-contained as a LaTeX source file.

Run `python3 check.py` using the Python standard library with assertions enabled. Compare the output with `check.txt`. Finite checks do not certify the analytic proofs.

## Status

This is an unrefereed preprint. The equivalences do not establish RH. The author posed the research question and contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** OpenAI Codex developed the arguments, drafted the manuscript, wrote the code and assisted with the internal review. Astra (OpenAI Codex) assisted with the Lean supplement and the editorial revision.

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
