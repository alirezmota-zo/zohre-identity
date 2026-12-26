# One exceptional set for the two Bernoulli-product limits

Supplement to [Small values of rational Bernoulli products and the Riemann zeros](../../../papers/zero-spectrum/bernoulli/bernoulli.pdf) by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

## Scope of the proof

This supplement checks the deduction of the common exceptional set and both limits from the estimates in [Theorem 1.1](../../../papers/zero-spectrum/bernoulli/bernoulli.tex#L65-L76). In the paper the two sequences are the absolute logarithm of the product at m² and the absolute difference of that product from one. The exponent d is θ − 2.

For each sequence D the inputs in `Bounds D d` are the following.

* Eventually D(m) ≤ C m^d / log m for some real C.
* For each ε > 0 there are positive constants C and η such that, for all large natural X, the number of integers 2 ≤ m < X with D(m) < m^(d − ε) is at most C X exp(−(log X)^η). The paper's estimate through X suffices for this strict cutoff.

The Lean statements work with abstract real sequences. The constants may differ between sequences and the decay exponent may depend on ε. The proof leaves the analytic estimates for the actual products, the improved count when θ is attained, and the separate rational criteria of Theorem 1.2 outside its scope.

## Proof map

* `RareSets` cuts a tail from each of countably many sets of finite reciprocal sum. It bounds the tail sums by a geometric sequence and proves that their union still has finite reciprocal sum.
* `DyadicThin` compares the decay factor with the reciprocal square of log X at large X. On a dyadic block the reciprocal weights are bounded by the inverse of its left endpoint. The resulting series over blocks converges.
* `Typical` combines the two exceptional sets at each ε = 1/(k+1), k ≥ 0. It adjoins both entire sets at ε = 1 to the union of tails, excluding every zero for m ≥ 2. The theorem `BernoulliTests.typical_both` proves that the complement is unbounded and both logarithmic ratios tend to d along it. The positivity assertion guarantees that no logarithm of zero enters either limit.

## Reproduction

Run from the repository's `lean` directory, with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The 15 queries use only `propext`, `Classical.choice` and `Quot.sound` or a subset.

```sh
set -eu
modules=$(awk '$1=="import" && $2 ~ /^Mathlib[.]/ {print "+" $2}' ../formal/2026-12-27/bernoulli/*.lean | sort -u)
lake build $modules
lake env sh -eu <<'CHECK'
export LEAN_PATH="$PWD/../formal/2026-12-27/bernoulli:$LEAN_PATH"
cd ../formal/2026-12-27/bernoulli
for m in RareSets DyadicThin Typical
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v Typical
CHECK
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
