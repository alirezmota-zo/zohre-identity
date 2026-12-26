# Mathematical audit of The minimum of the Voros coefficients

Version v1 · 22 December 2026 · AI-assisted internal review

The review found no remaining mathematical gap in the stated results. The global minimum depends on two prior arithmetic theorems. The exact spectral criterion has a proof independent of those two inputs. The audit is neither external peer review nor formal verification. Priority has not been assessed.

## The global minimum

The definition agrees with [Voros, equations (29) and (35)–(36)](https://arxiv.org/pdf/1703.02844v3#page=11). The first two coefficients follow by taking the residues. The first is below 1/14, and the second is above 20/231, which exceeds 3/40.

* Each positive ordinate contributes one paired factor, with multiplicity. Reflection supplies conjugate partners when the displacement is nonzero. The logarithm extends in the endpoint variable throughout the right half-plane. Its sign on the positive ray fixes the phase. Evaluating the product at 3/2 bounds the sum of inverse squared ordinates by 1/41, counting positive ordinates only.
* The change of variable reverses the integral limits. Its weight increases from 1/S. Integration by parts gives a lower bound with loss below 4 per inverse squared ordinate. The rational cosine bound uses the lower phase estimate only where the multiplying bracket is nonnegative.
* The complex endpoint adjustment for the rational minorant costs at most 2 per inverse squared ordinate. Differentiating the paired product yields exactly one third of L(S) plus two thirds of S times its derivative. On the real ray concerned, the Euler series and the digamma and trigamma inequalities have the required signs.
* For n at least 3 the local box controls the low endpoints. At high endpoints the kernel logarithm is at most 7/24 in absolute value. These estimates apply on disjoint sets, so the loss is at most 7W/5 in total. The resulting lower bound exceeds 937/12300, leaving a margin of 29/24600 over 3/40.
* The revised proof spells out the harmonic sum, the bound for the two reciprocal kernel values, and the estimate on the complex denominator.

## Imported arithmetic and its scope

The actual source was checked at revision 72fead102f663d5c7a407964a13dc0cf9d977207 of the shortened Lean proof. In particular the [twist lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/QuadraticTwist.lean#L796) applies since 9239 is 7 modulo 8 and is coprime to 18480. The [one-sided estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L200) permits a different prime and starting point at each index. Taking half the box width as epsilon makes the positive part integrable with the weight in Proposition 3.

The [remainder definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L56-L66) gives the finite part D₀ minus 1/φ(q). This cancels the simple pole of the Mellin transform at 1. The revised manuscript gives the quantitative prime number theorem error sufficient for the [limit of the remainder](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeNumberTheorem.lean#L233). A bare asymptotic would not suffice for that justification.

In the twist-free box all real poles of the transform of the remainder have positive residue. Its negative part would therefore have negative residues at real poles to the right of the claimed boundary, impossible at a real abscissa of convergence. The untwisted zero multiplicities add, including the principal character. The shrinking boxes together already imply RH. This is a consequence of an existing arithmetic proof and makes no independent claim to resolve RH.

## Exact spectral criterion

The sum of two consecutive phase kernels contains an extra factor with denominator z plus or minus the next node. It cancels the growth in the telescoping product bound on both sides of the critical line. The resulting bounds for the sum and the weighted difference exceed their advertised constants by 103/16400 and 87/28700 respectively. The integration by parts estimate below height S and the elementary phase estimate above S give logarithmic growth of the sum.

The finite interpolation identity follows by subtracting consecutive products. The paired kernel decays at infinity, permitting right closure with a clockwise contour. Its sign compensates the sign of the Cauchy kernel. The residual integral is bounded by a convergent integral times N raised to 3/4 minus the real part of s. The revised argument gives a compact-set majorant for normal convergence. Exponentiation then gives a zero-free half-plane by the identity theorem. The supremum and limit superior agree even if the maximal displacement is never attained. Neither the minimum theorem nor the new arithmetic inputs enter this part of the proof.

## Appendix and computational checks

The appendix uses the [finite verified height](https://arxiv.org/pdf/2004.09765#page=2), the [zero count](https://arxiv.org/pdf/2107.06506#page=2) and [Corollary 1 and Table 1 of Chourasiya and Simonič](https://arxiv.org/pdf/2507.15184v2#page=2). The review covered the endpoint conventions, multiplicities, the phase approximation, partial summation, density exponents, convex interpolation and the three exponential integrals. The endpoint bounds give a margin above 2 throughout 512 through 10^59. This range refers to coefficient indices.

The original two script outputs reproduced exactly. The additional standard-library check verifies 528 residue weights, two moment formulas through n = 32 and 1,200 rational interpolation evaluations. The 15 numerical comparisons include complex endpoints. The largest absolute difference was approximately 5.23 × 10^−82 or less. These tests check formulas and constants. The infinite arguments remain subject to mathematical review.
