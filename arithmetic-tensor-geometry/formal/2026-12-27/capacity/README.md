# Twelve products at an arbitrary integer modulus

Supplement to [How many bits can a low-rank tensor carry?](../../../paper/Tensor-Capacity.tex) by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

## Statement

Let n ≥ 1, k ≥ 2 and w ≥ 2 be integers. Put N = 2ⁿ and P = Nᵏ/N. For real K ≥ 256 put H = max(log₂ w, log₂ K). The theorem `Twelve.Concrete.binary_coverage` in `FullCoverage.lean` gives one nonnegative integer b ≤ 12288 H P / k that works for every binary array T on the k-fold product of the N labels.

For each T there are twelve products of one-site rational tables, with sum Z, and integer arrays g and y. At every position x they satisfy

* 2ᵇ Z(x) = y(x)
* |T(x) − Z(x) − w g(x)| ≤ 1/K.

The grid constraint applies to the sum. The local tables may require more precision. The proof chooses the covering addresses before assigning any target values. The final statement quantifies the precision before the target and returns the tables after it.

## Proof guide

1. The six Radix modules give descending interpolation on a selected set of sites. They use full binary row rank in marked fibres and a separation condition after unmarked occupied rows.
2. The covering argument uses the second moment of binary-word collisions and the invariance under coordinate flips. Twelve independent coefficient lists suffice to cover every word by a good residue.
3. A minimal binary dependence supplies a circuit witness. The carry estimate counts exceptional tuples. Modular lifting from independent binary rows gives the two local frequency bounds used in `WitnessMass`. The frequency argument uses an auxiliary group of power-of-two order. The final modulus w is arbitrary.
4. `BinaryIncidence` specializes the circuit bound for m ≥ 1024 and gives a list with at least half the residues independent and of controlled size. The twelve-list argument uses the mass of dependent residues alone.
5. The concrete address construction separates blocks by empty intervals and uses a checksum for the high digits. The ordinary construction covers small k. `FullCoverage` applies the circuit estimate at the suffix dimension and specializes the budget.

The result covers the binary incidence lemma and the twelve-product corollary. It does not establish all VC-dimension bounds, the general capacity estimates or the random-target agreement theorem.

## Reproduction

Run from the arithmetic-tensor-geometry directory containing the Lake project. Use Lean 4.28.0 and Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The 35 sources include 142 axiom queries. Only `propext`, `Classical.choice` and `Quot.sound` are expected.

```sh
set -eu
modules=$(awk '$1=="import" && $2 ~ /^Mathlib[.]/ {print "+" $2}' formal/2026-12-27/capacity/*.lean | sort -u)
lake build $modules
lake env sh -eu <<'CHECK'
export LEAN_PATH="$PWD/formal/2026-12-27/capacity:$LEAN_PATH"
cd formal/2026-12-27/capacity
for m in RadixLift FiniteCover CircuitEnvelope RadixStep ProbabilityCover WordSymmetry RadixLayers WordCollision CarryCount RowEvaluation RadixProduct GoodResidues CircuitWitness ModularRows RadixTensor CircuitCount WitnessRows RadixSubset WitnessMass TwelveProduct TwelveBudget WordBlocks Ordinary TwelveConclusion Checksum EmptyIntervals BinaryRange LiftedRange SiteSums ConcreteAddress ConcreteBudget TwelveCorollary CoverageInput BinaryIncidence FullCoverage
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v FullCoverage
leanchecker --fresh -v BinaryIncidence
CHECK
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
