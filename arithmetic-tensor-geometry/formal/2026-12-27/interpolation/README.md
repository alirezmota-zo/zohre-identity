# Polynomial interpolation for a diagonal tensor

Supplement to [The precision cost of a diagonal tensor](../../../paper/Precision-Cost-Addendum.tex#L74-L134) by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

## What the decoder returns

Each label determines one input polynomial and one linear readout. Given a label y, the readout applied to a product of d inputs returns 1 if all d labels equal y, and 0 otherwise. The same input table works for every y. This is the polynomial identity used in Sections 3 and 4 of the addendum.

Let R be a nonzero commutative ring with 2^q = 0. Let f be monic of degree t > 0 and put S = R[T]/(f). Supply a surjective ring homomorphism from S onto a finite field K. Require each kernel element to be divisible by 2 in S and the number J of outer labels to be at most the size of K.

* `monic_one` constructs a code on the outer labels. Put w = d(t−1)+1. Each input has degree at most B = (J−1)w + t−1.
* `monic_two` constructs a code on pairs of outer and inner labels with the same input bound B. It takes an inner code with individual input degrees at most D and requires dD < t. In the paper the inner **product** budget is dD. The outer code multiplies the inner value and the outer basis polynomial in S[X] before lifting the coefficients. A mismatched outer label gives zero. If all match, the degree inequality lets the decoder recover the inner product unchanged and then apply its readout.
* `Code.restrict` accepts any injection of labels into available slots. For positive d, J and t, `product_degree` gives the budget identity dB+1 = (d(J−1)+1)(d(t−1)+1) ≤ d²Jt. An actual product may have smaller degree.

## Proof and sources

`OuterNodes` lifts inverses of node differences by a finite geometric sum. It adapts the rational Lagrange calculation in [Discovery/Interpolation.lean](../../../Discovery/Interpolation.lean#L18-L47). `KroneckerDecode` substitutes X = z^w and T = z. The remainder and quotient of each exponent on division by w recover the two powers. `CoefficientLift` bounds coefficient degrees in the product by d(t−1), so the blocks stay disjoint. `TwoInterpolations` proves the two decoding identities. `MonicStages` uses polynomial remainder modulo f to construct the linear representatives.

The [addendum's references](../../../paper/Precision-Cost-Addendum.tex#L204-L210) include FLINT on Kronecker substitution, Escudero, Hong, Liu, Xing and Yuan on reverse multiplication-friendly embeddings, and Cramer, Rambaud and Xing on lifting. The paper discusses the precision model of [OpenAI, Theorem 2.1 and the discussion following Theorem 6.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex).

The proof leaves open the uniform construction of the binary irreducible lifts and residue maps of the required sizes, the choice of layer sizes, integer coefficient lifts, group assembly, Laurent mass and error estimates, and the resulting precision bounds. Theorem 4.1 as a whole and the curve construction remain outside this supplement. Theorem 5.1 and the companion [Chinese remainder theorem argument](../../../paper/Theorem-5.1-CRT.tex) concern the same precision window.

## Reproduction

Start in the arithmetic-tensor-geometry directory containing the Lake project. Use Lean 4.28.0 and Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The five modules contain 33 axiom queries, including queries on definitions. The expected dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
modules=$(awk '$1=="import" && $2 ~ /^Mathlib[.]/ {print "+" $2}' formal/2026-12-27/interpolation/*.lean | sort -u)
lake build $modules
lake env sh -eu <<'CHECK'
export LEAN_PATH="$PWD/formal/2026-12-27/interpolation:$LEAN_PATH"
cd formal/2026-12-27/interpolation
for m in OuterNodes KroneckerDecode CoefficientLift TwoInterpolations MonicStages
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v MonicStages
CHECK
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
