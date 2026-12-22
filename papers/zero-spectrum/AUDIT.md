# Prepublication mathematical audit

22 December 2026 · Preprint v1 · AI-assisted internal review

The review found no remaining gap in the stated implications after the clarifications below. It supplies neither external peer review nor a formal verification of the analytic arguments. Priority has not been established. Neither paper proves the Riemann hypothesis (RH).

## Triangle products and the full positivity criterion of Voros

The target is the equivalence conjectured in [Voros, §3.4](https://arxiv.org/pdf/1703.02844v3#page=22) for the discretised coefficients. Voros had already presented the asymptotic alternative. The paper proposes an all-index proof for that sequence. Translation by 1/2 gives the same kernel and normalisation, with the first term equal to 3 log(π/3)/2.

### Forward implication and finite bound

* The real logarithm exists by the eta series and reflection. Paired factors need no linear exponential by evenness. The estimate on the first possible ordinate uses the paired product at 2 relative to 1 independently of the contour argument. This avoids circularity when controlling the logarithms. The sum of inverse squared heights counts both signs.
* The right closure is clockwise. On each horizontal cut the upper minus lower jump is 2πi times the multiplicity. With the left line traversed upwards the formula consequently has a positive slit term and a negative vertical term. The exclusion intervals for safe closing heights have total length O(log m / m). The revised proof gives the contributions of near and far pairs separately.
* The vertical bound uses [Binet's formula](https://dlmf.nist.gov/5.9.E10_2), the [partial fractions of coth](https://dlmf.nist.gov/4.36.E3) and [Hasanalizade, Shen and Wong, Corollary 1.2](https://arxiv.org/pdf/2107.06506#page=2). Reflection adds one full turn for each positive ordinate passed. The product telescopes in modulus on the displaced line. Substituting A = 1024 gives an upper bound below 0.912, decreasing thereafter.
* In the model integral the apparent pole at 2 cancels. The revised proof displays the difference quotient. The lower bound at n = 512 exceeds 3.2988 and increases thereafter. The high end of the asymptotic comparison costs O(n^(-1/2)) after integration.
* On RH the slits contribute less than 0.051. For the unconditional range [Platt and Trudgian, Theorem 1](https://arxiv.org/pdf/2004.09765) supplies height 3 × 10^12. The midpoint variation bound and partial summation over both signs give an additional cost below 0.017 for n up to 10^30. Consequently the lower bound exceeds 3.29 − 0.912 − 0.051 − 0.017 = 2.31 on that range starting at 512. This is a bound on indices. The published zero verification was used as an input and was not rerun.
* The integer program checks the first 512 signs by outward rounding. The audit checked the tangent recurrence, Machin series, log tail, integer divisions, residue signs and interval ordering. The output reproduced exactly. A separate calculation using Bernoulli numbers, a different arctangent identity for π, decimal logarithms and the closed binomial weights yielded positive lower endpoints and intersecting intervals at every index. Both lower bounds round down to 0.0691763957719357 at 16 places.

### Converse and additional claims

* The sign equivalence requires only the crude growth bound from the slits and the adjacent-difference estimate. In the finite interpolation identity the residual integral is O(N^(3/4 − Re s)). The two consecutive kernels average at n + 1/4. The first-order gamma correction vanishes, giving a normally convergent error series in the stated open strip.
* A smaller growth exponent would give a holomorphic continuation through an actual pole of the logarithmic derivative. This argument works for a supremum that is never attained. Along a subsequence with growth above a smaller positive power, adjacent transformed terms differ by o(1), forcing opposite signs after restoring the alternating factor and the logarithmic model.
* For the separate expansion over all heights, truncation at (log n)^8 keeps the gamma error uniform. On Re z ≥ −3/4 the differentiated amplitude is summable. On the rest of the slits its logarithmic loss is absorbed by n^(−3/4). The revised proof gives explicit orders for the lower endpoints and the integrated gamma error. Under RH the frequency weights are absolutely summable, permitting logarithmic averaging even at coincident frequencies. The energy counts squared multiplicities. The paired logarithmic derivative counts them linearly.
* The compensated triangle inputs have zero net power of π. The chain factor in each logarithmic derivative cancels the dilation of the denominator. The recursion contracts by at least the factor 29/41 and terminates in a zero-free region. Recovery concerns exact infinite data. The rational matrix tests and numerical round trips do not prove stable inversion.

## When sparse triangle products fail to determine the zeta spectrum

* The strip condition permits the half-plane logarithm and a polynomial growth bound. The disc map has Blaschke deficit 2/x at large real samples. The local dilation identity leaves only a constant and a quadratic term in the log quotient. The paired Hadamard products and the normalisation remove the remaining freedom.
* In the window product the linear terms cancel. The summable tail limits exponential type and the sinc factors supply rapid decay. The recentered lattice comparison now treats the artificial zero separately before applying the maximum principle. The outer comparison is summed per term. Ties at half a lattice spacing cause no singularity.
* The construction uses two sufficiently close zeros counted with multiplicity under RH. The stride and inner radius are fixed before choosing the perturbation size. The starting index is then chosen so both Rouché comparisons and the real-axis lower bound apply. No simplicity hypothesis is needed.
* Theta inversion gives the boundary derivative −1/4, cancelling the constant term. Shifting the inverse Fourier contour down and choosing a = 2π exp(2u) leaves exponential decay beyond the leading kernel. This permits one positive perturbation size for every u.
* The double-sinc example supplies its double zeros directly and skips the zeta zero-count estimate. It proves unconditional sharpness for the abstract class. The construction at the actual Xi function assumes RH. The alternatives need not have an Euler product or an ordinary Dirichlet series with the same completion.
