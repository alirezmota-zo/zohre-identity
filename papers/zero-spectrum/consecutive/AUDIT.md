# Internal mathematical audit

**Consecutive Voros coefficients and the Riemann zeros**  
Ali Reza Motavalli · v1 · 22 December 2026

This is an AI-assisted internal review of the arguments in the preprint. No unresolved proof gap was identified in these checks. The paper has had no external peer review or proof-assistant verification. The checks do not establish priority.

## Identifying the prediction

[Voros, Eq. (88) and Fig. 7](https://arxiv.org/pdf/1703.02844v3#page=27) averages the consecutive errors with indices $n$ and $n-1$. The manuscript uses $n$ outside the average and centres each error at the logarithm of its own index. Replacing both logarithms by $\log n$ would change the predicted constant. The paper leaves the pointwise limit open.

## The forward implication

1. **Smooth model.** The sum of twice the nodes is $2n^2+n$. Consequently half the logarithm of half this sum gives $\log n+1/(4n)+O(n^{-2})$. The derivative bound on $[2,4]$ controls the apparent singularity at 2. The factor $\exp(-A/t)$ in the large-$t$ error is needed for the integrated $O(n^{-2})$ bound.
2. **Boundary poles.** RH enters at the choice of a global branch in the right half-plane. The apparent pole at $1/2$ is removable. The logarithmic derivative has residue equal to multiplicity, and subtraction of the smooth term leaves a uniformly square-integrable error after the local simple poles are removed. The unit-interval count bounds the scaled squared norms of the pole sums by a summable multiple of $\log^2(2+|k|)/(1+k^2)$. This allows truncation before taking the boundary limit. No uniform lower bound on zero spacings enters. Both signs count and a multiple pole location contributes the square of its multiplicity.
3. **Normalisation.** With Fourier kernel $e^{-ity}$, Plancherel gives the factor $u/\pi$ on the transform side. Each individual simple pole contributes one after scaling. For the positive measure with distribution function $A_0$, the substitution $2u=v/Y$ gives the limiting transform $C/v$. After exponential weighting, moments determine a finite measure on $[0,1]$. Approximation at the two continuity points yields $A_0(Y)\sim CY$. Partial integration gives $-C+2C=C$ for the scaled tail.
4. **Legendre transfer.** The odd polynomials are normalised on the half interval by $\sqrt{4n-1}$. Taking negative residues of the reflected Mellin transform gives the factor $1/2$ in the coefficient identity. The derivative form of Bessel's inequality bounds the high modes of a smooth cutoff. Low modes have norm at most $2Nr$ times their full norm on $(0,r)$. Using radii $N^{-1-\eta}$ and $N^{-1+\eta}$ first and then sending $\eta$ down to zero preserves the constant. The Fourier cutoff error is polynomially small for every fixed positive $\eta$.
5. **Last factor.** The coefficient multiplier squared is $n/(4n-1)$, tending to $1/4$. Cauchy–Schwarz removes the square-summable error at the required scale. Subtraction of tails gives the stated little-oh bound on dyadic averages. No rate of convergence of the tail asymptotic is assumed.

## The reverse implication and the other results

The converse begins with the series condition alone. Alternating telescoping bounds the residual by $O(\sqrt{\log n})$. The finite interpolation identity is derived on a line to the right of all shifted zeros. Its remainder tends to zero there without RH. Only then is the coefficient bound used to continue the series and exponentiate it. This avoids assuming the zero-free half-plane being proved.

For local recovery the inputs from [the earlier minimum paper](https://github.com/alirezmota-zo/zohre-identity/blob/df784f4d9213f68562272ef65774986aba4e3128/papers/zero-spectrum/minimum/minimum.pdf) are the classical adjacent-pair bounds and endpoint formula. Its arithmetic minimum argument is unused. Ingham's estimate is used at a fixed real part strictly between $1/2$ and $3/4$. The product cancels all unwanted poles even at multiple zeros, since a logarithmic derivative has only simple poles. The exponential rates of the test are independent of the selected zero. This permits choosing the rate before choosing the zero. The sparse statement uses the variation of the alternating, endpoint-corrected coefficients. The category result supplies no particular base.

In Appendix A the left-line estimate comes from [the earlier spectrum paper](https://github.com/alirezmota-zo/zohre-identity/blob/df784f4d9213f68562272ef65774986aba4e3128/papers/zero-spectrum/spectrum.pdf). The split at height $n^{2/3}$ keeps the logarithmic gamma error bounded. The Taylor radius exceeds the integration length by $1/8$ uniformly. The majorant $|\gamma|^{-9/8}$ is summable, and the convex exponent at both endpoints is below $-0.70$. This justifies summing the finite expansions.

## Finite checks

The script passed 32,896 rational weight and Legendre comparisons and 512 rational interpolation tests. The numerical run used 316 decimal digits. The test with a repeated artificial ordinate checks the multiplicity convention independently of any zeta-zero table. The numerical values are diagnostics only. A finite list cannot certify the asymptotic or the Riemann hypothesis.
