# Integral lifts and the cost of modular computation

**Ali Reza Motavalli MBBS MA MSc MHPE**  
Lean 4 sources accompanying the manuscript dated 15 December 2026

**Partial formalisation.** [Coverage](COVERAGE.md) tracks each of the manuscript's 35 numbered results. The two audit files also include supporting lemmas. Counting Lean declarations would overstate the number of completed paper results.

The input is the 39-page file `Tensor-Limits.pdf` with SHA-256
`2b6f0001e319a0c677f17c4f0927fea6bc269f1853845274a41a97e70c941718`.

## Main entry points

| Mathematical statement | Lean source |
| --- | --- |
| Rational CP rank for integral lifts, the exact binomial expansion and the limit invariant under positive powers of the modulus | [Lifts](geometry/Geometry/Lifts.lean), [Rates](geometry/Geometry/Rates.lean), [Limit](geometry/Geometry/Limit.lean), [Grid](geometry/Geometry/Grid.lean) |
| The finite projection and deletion estimate with explicit slice hypotheses | [Histories](geometry/Geometry/Histories.lean) |
| Rational polynomial parity compression | [Signatures](TensorLimits/Signatures.lean), [Weights](geometry/Geometry/Weights.lean), [Compression](geometry/Geometry/Compression.lean) |
| Active sets of sparse inequalities | [Faces](geometry/Geometry/Faces.lean) |
| Cancellation cost of exact tensor readings | [Normalize](geometry/Geometry/Normalize.lean), [Product](geometry/Geometry/Product.lean), [Profiles](geometry/Geometry/Profiles.lean), [Cancellation](geometry/Geometry/Cancellation.lean), [Exact](geometry/Geometry/Exact.lean) |
| Rational circuits with division, effective grids and local quotient polynomials | [Division](TensorLimits/Division.lean), [Binomial](geometry/Geometry/Binomial.lean) |

[Selected statements](reports/statements.txt) gives the Lean types, including the hypotheses, of 37 central declarations. The corresponding queries are in [Statements.lean](geometry/Statements.lean).

### Two proof details

For Lemma 9.3, take an independent spanning subset of the tight normals. Their sum exposes the same active set at feasible points and has integral ℓ¹ norm at most sd in dimension d when each normal has norm at most s. The signed unary encoding uses at most (s + 2)d bits. At s = 3 the resulting bound is 2^(5d), which implies the paper's 2^(8d).

For Corollary 9.4 the proof treats the products directly. It absorbs their local denominators into row pivots, truncates after separating the residue masks, and counts the remaining precision profiles with the telescoping weights 1/(1+j) − 1/(2+j). At integer budget U, the number of binary tables is at most 2^(14kNU) across all numbers of products. The declaration `TensorLimits.Products.exactClass` includes the grid, modular shifts and tolerance. The hypothesis is an even modulus and 2^b < K. The condition on the product of the (2 + rⱼ) is the integer form of the logarithmic charge bound. The proof does not require the general masked graph counting theorem.

## Reproduce

Use Lean 4.28.0, Lake, Bash, Python 3 and Git. The first package uses the Lean standard library. The second imports that package by relative path and pins Mathlib to [8f9d9cff6bd728b17a24e163c9402775d9e6a365](https://github.com/leanprover-community/mathlib4/commit/8f9d9cff6bd728b17a24e163c9402775d9e6a365).

From this directory run

```sh
bash check.sh
```

The first run needs network access to obtain Mathlib and its cache. If matching compiled Mathlib modules and all their dependencies are already on `LEAN_PATH`, use the local build route used for these reports.

```sh
bash check.sh --offline
```

To build only the standard-library part run

```sh
lake build
lake env lean Audit.lean
```

The check script regenerates the module imports and axiom queries from the source files, then checks the reports for unexpected dependencies. The reports cover public declarations introduced with `theorem` and `lemma`. Private lemmas used by those results are reached through the dependency traversal. An axiom report does not rule out a strong hypothesis in a theorem's type. For example, the upper estimate of Theorem 2.2 explicitly accepts `FixedPowerBound`.

- [Standard-library dependencies](reports/stdlib-axioms.txt)
- [Mathlib-dependent proofs](reports/geometry-axioms.txt)
- [Statement queries](geometry/Statements.lean)

## Contributions

Ali Reza Motavalli conceived the research programme. ChatGPT (OpenAI) developed the arguments and prepared the manuscript and this Lean implementation.
