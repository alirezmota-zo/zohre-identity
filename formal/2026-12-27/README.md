# Ratio reconstruction and estimates for the Voros coefficients

Lean supplement to six papers by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

## What the proofs establish

### [Reconstruction from sparse ratios](../../papers/Recovery.pdf)

`UnboundedRatios` treats the general interpolation argument after the two quadratic families. For an unbounded set of integer indices, the selected index at pivot r is at least r + 2. For an enumeration, `from_enumeration` supplies the first eligible position. The sampling rule is independent of the observed ratios. The estimates cover interpolation of log ζ for real arguments at least 3, simulation of the original readout, prime truncation error at most 4/N for N > 0, and the rank test. The latter retains the Riemann hypothesis and a ranked ordinate as explicit inputs. For M ≥ 1 and admissible data, the decoder returns the least passing grid point if one exists. Its distance from the ranked ordinate t is at most 2/M. At least one trial passes for M ≥ t + 1. Convergence holds when each scale uses either the exact samples or the specified finite-prime data. These are exact-real theorems. A runnable interval evaluator, a complexity bound and extraction of individual ratios from cancelled products remain separate.

### [Triangle products and the positivity criterion](../../papers/zero-spectrum/spectrum.pdf)

`SignTransfer.tail_bound` proves that the displayed finite-height error expression at H = 3 × 10¹² is below 0.017. `finite_transfer` gives the margin 2.30 under the component bounds. `finite_range` and `positive` require the positive initial segment through 512 and the respective decomposition estimates for later indices. The attached code does not establish the vertical, slit or zero-count estimates or reproduce the interval program in Lean.

`Alternating` proves the sign step for a sequence with a logarithmic model plus an alternating residual. The residual must have successive differences tending to zero and magnitude greater than nˢ infinitely often. For every 0 ≤ b < s, the sequence exceeds nᵇ and falls below −nᵇ infinitely often. The contour expansion and the analytic implication from an off-line zero to this growth are inputs to that application.

### [Sparse triangle sampling](../../papers/zero-spectrum/ambiguity.pdf)

`SparseTriangle.sampling_unique` uses f(z) = F(iz) and g(z) = G(iz). The functions are entire, nonzero at zero and normalized to 1/2 at 1/2. They have paired Hadamard representations and logarithms on Re z > 1 that are real on the real ray and satisfy a cubic growth bound. If the scales are distinct, tend to positive infinity and have a divergent reciprocal sum, eventual agreement of the triangle samples forces equality. The proof uses Jensen’s formula, the entire cross-product identity and propagation of zero orders. Establishing the analytic representations for the paper’s class and the convergent-sum counterexamples remains separate. The perturbation at Ξ retains the Riemann hypothesis.

### [Consecutive Voros coefficients](../../papers/zero-spectrum/consecutive/voros.pdf)

`WeightedTail.asymptotic` assumes xₙ = aₙ bₙ + eₙ and aₙ² = n/(4n−1) eventually. Both b² and e² are summable. The log-weighted tail of b² tends to C and the tail of e² multiplied by log N + log² N tends to zero. The log-weighted tail of x² then tends to C/4. For xₙ = rₙ/√n, the eₙ here is the additive residual in the Legendre comparison, distinct from the paper’s earlier sequence with the same letter. Given summability of rₙ²/n and the weighted limit, `dyadic` proves that log N times the mean square of r over [N,2N) tends to zero. The coefficient estimates, projection limit and identification of C with the zero sum remain analytic inputs.

### [Pointwise smoothing and dyadic moments](../../papers/zero-spectrum/smoothing/smoothing.pdf)

`VorosKernel` proves the complex multiplier identity and dyadic estimates. `VorosSmoothing` sums a supplied contour decomposition and uses a separate individual bound for the three-term statistic. The unconditional analytic derivation of that decomposition is outside the supplement.

The moment modules treat real p ≥ 1. They assume a scaled expansion, denominator and low-frequency bounds, and uniform square-sum control of high frequencies with bounded real multipliers. They prove uniform subset estimates and convergence for fixed p on sufficiently large subsets. The lower estimate needs additional fixed-cutoff correction and first-frequency projection data. `VorosQuadrature` supplies the logarithmic quadrature error from uniform bounds and Lipschitz estimates at a fixed cutoff. Instantiation for the zeta zeros, including the required analytic approximation and isolation estimates, remains outside Lean. The moment conclusions for the actual coefficients retain the Riemann hypothesis.

### [Limits of pair-correlation estimates](../../papers/zero-spectrum/limits/limits.pdf)

`BandChoice.coefficient_obstruction` assumes uniform separation of the two choices at each sufficiently late stage for every assignment, a positive separation scale and a bound tending to zero for future changes after agreement through that stage. It constructs one sign assignment giving persistent coefficient bias along indices tending to infinity. Any further predicate imposed on the chosen assignment must already hold for all assignments. The comparison lists, correlation estimates and bias calculation remain separate. A comparison spectrum may depend on the prescribed constant in the second case.

## Reproduction

Use the two directories separately. Each command must succeed. The 102 axiom queries across the added files use at most `propext`, `Classical.choice` and `Quot.sound`.

### Recovery

Start in the repository’s `lean` directory with its Lean 4.35.0 toolchain and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The source of `Reconstruction` is the existing module in this checkout. Run with POSIX sh from a clean checkout.

```sh
set -eu
lake build +Zohre.Corollary +Zohre.Tails
lake env sh -eu <<'CHECK'
export LEAN_PATH="$PWD/../formal/2026-12-27/recovery:$LEAN_PATH"
cd ../formal/2026-12-27/recovery
cp ../../../reconstruction/Reconstruction.lean .
lean -j1 -o Reconstruction.olean Reconstruction.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o UnboundedRatios.olean UnboundedRatios.lean
leanchecker -v UnboundedRatios
leanchecker --fresh -v UnboundedRatios
CHECK
```

### Analysis

The other proofs are independent of the recovery modules. Use Lean 4.34.1 with Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run with POSIX sh from the `analysis` directory in this supplement. The Lake file pins the direct dependency. The build command lists all direct Mathlib imports.

```sh
set -eu
modules=$(awk '$1=="import" && $2 ~ /^Mathlib[.]/ {print "+" $2}' *.lean | sort -u)
lake build $modules
lake env sh -eu <<'CHECK'
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in SignTransfer Alternating TriangleJensen TriangleOrders TriangleSampling WeightedTail BandChoice VorosKernel VorosSmoothing VorosTail VorosMoment VorosDyadic VorosDenominator VorosEstimates VorosUniform VorosQuadrature
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
for m in Alternating TriangleSampling WeightedTail BandChoice VorosSmoothing VorosQuadrature
do
  leanchecker --fresh -v "$m"
done
CHECK
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. `UnboundedRatios` adapts the published Reconstruction and Second modules. The manuscripts record the assistance used for the original papers.
