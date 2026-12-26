# Finite specialization, network costs and binary incidence tensors

Supplement to two papers by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

## One network must carry every cut

For a finite rational table, `Specialization` proves the original `Discovery.Interpolation.Specialize` premise. The proof adjoins the finitely many coefficients to ℚ, passes to a maximal-ideal quotient and uses a primitive element. The side constraints, number of terms and table identities survive the passage to a finite simple extension. For a nonempty set of sites this also gives the field input to the interpolation argument.

`OptimalCost` uses the archived `Feasible` predicate, including the relative error allowance 100⁻ᵏ. The lower inequality holds for every feasible budget. The two-sided estimate and rate apply to the **infimum** of those budgets. The upper argument requires an actual feasible construction within the stated price for each admissible alphabet at the rounded copy count. It does not assume that an arbitrary feasible budget is minimal. The proof constructs the infimum comparison from that existence hypothesis.

The matrix minor estimates, contraction input and existence of these copy networks remain hypotheses. The fixed error allowance does not cover the construction for an arbitrarily prescribed smaller error. The original four-input network theorem remains unchanged.

## The precision cost of binary incidence tensors

Section 4 uses d = k − 1, h = q + kn and μ equal to the number of Smith factors of the incidence flattening that are nonzero modulo 2^q. The six modules beginning with `Smith` prove the following statements including singular binary tables.

* At each b < h, M products are feasible exactly when M ≥ μ. The minimum precision is zero for M ≥ μ.
* For k ≥ 2, n,q ≥ 1, 1 ≤ N ≤ 2^n and 1 ≤ M ≤ μ the minimum b is attained. If M < μ then b ≥ h. The budget satisfies ((2k − 1)μ + M)h ≤ 2kM(h + b) and M(h + b) ≤ (12k − 9)μh.

`SmithWireless.exact_threshold`, `endpoint_zero` and `sharp_window` treat shared rational factors. The corresponding declarations in `SmithBorder` treat independent rational factors and complex border rank. Here complex border rank at most M means membership in the Euclidean closure of sums of M complex product tensors. The grid applies to the rational output. Vanishing of larger minors is preserved by closure, and the shared constructions supply the upper bounds in all three models. The two extra models impose the pointwise error bound from the manuscript. The shared predicate also records its squared-error consequence.

The archived `Discovery.Binary.normalized_window` retains its nonsingularity assumption. The subsequent extremal classifications are separate from this verification.

## Reproduction

From the arithmetic-tensor-geometry project directory use the archived Lean 4.28.0 toolchain and Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. These commands build the original libraries and every direct Mathlib import of this supplement, including the Jacobson ring module. The earlier project cache command alone omits the nested supplement directory. Each new module is checked with automatic implicit variables disabled and warnings treated as errors. The 52 axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
modules=$(awk '$1=="import" && $2 ~ /^Mathlib[.]/ {print "+" $2}' formal/2026-12-27/*.lean | sort -u)
lake build Discovery Binary Review Upper $modules
lake env sh -eu <<'CHECK'
export LEAN_PATH="$PWD/formal/2026-12-27:$LEAN_PATH"
cd formal/2026-12-27
for m in Specialization OptimalCost SmithColumns SmithWireless SmithConverse SmithBudget SmithBorder SmithExtension
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v OptimalCost
leanchecker --fresh -v SmithExtension
CHECK
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The proofs adapt the archived arguments in Discovery, Binary and Review. The manuscripts record assistance used for the original papers.
