# Convex sums and the two ordinate intervals

Supplement to [The first two zeta zeros from twenty products](../../../papers/Two-Zeros.tex) by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

## What the proofs establish

`TwoOrdinates.cap` applies to nonnegative entries bounded by b with total mass Y strictly between b and 2b. For a nonnegative convex function φ on [0,b] with φ(0) = 0, the series of transformed entries converges and its sum is at most φ(b) + φ(Y−b).

The proof splits at r = Y − b. If all entries are at most r, the chord from 0 to r controls the sum. Otherwise remove one entry x exceeding r. The remaining mass is below b, so one chord bounds its transformed sum by φ(Y−x). Convexity gives φ(x) + φ(Y−x) ≤ φ(b) + φ(r).

`TwoOrdinates.two_intervals` applies the mass estimate to the full list and then to the list after removing one occurrence. For a nondecreasing positive sequence γ indexed starting at zero, it proves 14.134 < γ(0) < 14.135 and 20.88 < γ(1) < 21.15. The strict separation is obtained without a distinctness assumption.

## Hypotheses

Each of the five test functions must be nonnegative and nonincreasing on the positive half-line, with sum one over the sequence. For each upper bound the corresponding h must factor through k on the tail via a nondecreasing convex function taking zero to zero. The ten strict numerical comparisons are explicit hypotheses. The separate interval checker, analytic construction of the tests, positivity of the slope polynomial and identification with the zero ordinates under RH are outside these Lean modules.

## Reproduction

Run from the repository's `lean` directory, with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The nine queries use only `propext`, `Classical.choice` and `Quot.sound` or a subset.

```sh
set -eu
modules=$(awk '$1=="import" && $2 ~ /^Mathlib[.]/ {print "+" $2}' ../formal/2026-12-27/ordinates/*.lean | sort -u)
lake build $modules
lake env sh -eu <<'CHECK'
export LEAN_PATH="$PWD/../formal/2026-12-27/ordinates:$LEAN_PATH"
cd ../formal/2026-12-27/ordinates
for m in ConvexCap OrdinateBounds
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v OrdinateBounds
CHECK
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
