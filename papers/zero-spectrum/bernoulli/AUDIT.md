# Internal mathematical audit

**Small values of rational Bernoulli products and the Riemann zeros**  
Ali Reza Motavalli · v1 · 22 December 2026

This is an AI-assisted internal review. No unresolved proof gap was identified in the checks below. The manuscript awaits external review. No formal verification or priority determination has been made.

## Normalisation and transform

* Euler's formula gives $b_{k+1}=2\pi^{-k-1}\xi(2k+2)$. The additional logarithm is affine and vanishes under the difference for $n\ge2$. Taking one difference of the factorial before applying Frullani's formula gives the positive sign of $I_{n-1}(2)$. The sign for $\log P_n$ is negative.
* The replacement of the binomial by the exponential costs $O(m^{-3})$ before multiplication by $m^2$. The integer sum is controlled by the integral and the maximum of a unimodal function. The continuous comparison starts at 2. The retained factor on $(1,2)$ cancels the singularity.
* Multiplying the measure by $u e^{-vu}$ produces the logarithmic derivative. Its pole at one cancels with the continuous term. The contour for $s+v$ ends at real part $-1/2$, so it crosses all nontrivial zeros and no trivial zeros. The gamma factor has its first pole at $s=2$. The residue at a zero has negative multiplicity. Uniform Stirling bounds allow integration in $v$. The omitted convolution is bounded on the required substrip.

## Close zeros and small values

1. **Density.** For an unattained supremum choose a fixed intermediate real part strictly above $1/2$. Ingham's theorem applied slightly to its left yields an exponent $p<1$ even after absorbing logarithms. Consequently $x^p\log x=o(x)$.
2. **Determinants.** Antisymmetry permits holomorphic division by the Vandermonde, including intersections of diagonals. Apply maximum modulus to the quotient minus one for the main determinant. Apply it to each minor quotient separately. Moving one variable at a time maintains the local count and leaves every pair separated after the later of their two moves. The reciprocal-distance sums are $O(\log^2 x)$. The integrated perturbation tends to zero since $d\log^2 x/x=o(1)$. The movement estimates an analytic quotient and makes no spacing assumption about actual zeros.
3. **Cluster.** A zero maximizing the penalised real part has ordinate $o(x)$. An empty annulus separates its cluster from the other retained nodes by a relative factor $x^2$. The determinant operator acts on the averaged terms exactly, with coefficients frozen before differentiation. The cluster product loses at most $\exp(O(\log^3 x))$. The remaining phases and gamma factors agree to relative error $o(1)$ uniformly within the cluster. Multiplicities are positive. Both Cauchy estimates cost at most $\exp(O(x^p\log x))$, which the fixed gap in real parts absorbs.
4. **Attained supremum.** The argument also covers RH. A diagonal subsequence of unit phases gives an analytic limit by a summable majorant. Averaging at one attained frequency gives a nonzero coefficient, ruling out a sequence of disk maxima tending to zero.
5. **Sampling.** The radius-eight disk about the selected point fits inside the original radius-ten disk in units of $u$. Jensen bounds the number of zeros in radius four, and Harnack on radius two costs a factor three. Discarding a closest sample for each zero prevents an arbitrarily small distance from spoiling the product estimate. The actual logarithms in a dyadic block have separation at least $1/(2M)$.
6. **Quantifiers.** The dyadic bound gives finite reciprocal sum at every fixed exponent loss. The exceptional set for the limit is a union of carefully chosen tails with summable costs, together with all exact zeros. A union of the full exceptional sets need not have that property.

## Logical scope

The strict upper margin uses RH only in the forward direction. The elementary bound from the paired product at 2 and 1 counts positive ordinates once with multiplicity. The gamma estimate then includes both signs. If RH fails, the small-value count applies to the two-sided passes with any fixed exponent loss below $\theta-1/2$. The eventual one-sided condition uses the separate Laplace-transform oscillation argument. The derivative bound costs only $O(1)$ when rounding to the nearest integer on the exponential scale. Infinitely many one-sided passes do not suffice. No independent proof of the sufficient arithmetic condition is supplied.

## Computation

The script verified both comparisons for all 19 integers from 2 through 20. It bounds the logarithms by directed rounding with a geometric tail at scale $2^{480}$ and checks the rational products directly at 2 and 3. The script also checks the rational constants used in the strict margin. The output reproduced exactly. No finite verification establishes the exceptional-set estimates.
