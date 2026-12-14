# Integral lifts and the cost of modular computation

**Ali Reza Motavalli MBBS MA MSc MHPE**  
Lean 4 sources accompanying the manuscript dated 15 December 2026

**Partial formalisation.** [Coverage](COVERAGE.md) tracks each of the manuscript's 35 numbered results. The two audit files also include supporting lemmas. Counting Lean declarations would overstate the number of completed paper results.

The input is the 39-page file `Tensor-Limits.pdf` with SHA-256
`2b6f0001e319a0c677f17c4f0927fea6bc269f1853845274a41a97e70c941718`.

## Results in this revision

The following are finite Lean statements. Each linked file contains the definitions or proofs, and [the statement report](reports/statements.txt) prints the types of 100 selected declarations. The [coverage table](COVERAGE.md) lists the missing parts of the manuscript separately.

### A single cubic tensor for every bit order

For n ≥ 8 set N = 2^n. The support `Selection.hardSupport` has exactly N³/4 positions. Permute the 3n input bits in any order and split them into three blocks of n bits each. For every positive q set h = q + 3n. A sum of M rational products on the 2^−b output grid, read modulo 2^q to accuracy 2^−h, satisfies

$$
N^2 h < 2048 M (b+h).
$$

The same tensor has an exact representation using N² products at b = 0. The [selection proof](geometry/Geometry/Selection.lean) also treats independent moduli and tolerances. See `hardSupport_size`, `hard_independent` and `hard_coupled_window`. The proof searches a finite space of coefficient vectors. Its search can take doubly exponential time in N³. No efficient entry algorithm or complex border version is claimed.

### Arithmetic circuits

For d vertices, p parameter leaves and total charge at most S, the [graph bound](geometry/Geometry/GraphBound.lean) gives at most 2^(6d+8p+5S) parity words. The [circuit equations](TensorLimits/Expansion.lean) allow repeated inputs and shared subexpressions. The [sparse face bound](geometry/Geometry/Faces.lean) uses at most 5d bits per active set. It encodes the sum of independent tight normals by a signed unary code.

For n ≥ 5 and D = 2^n, put

$$
t(n,r) = \min\{2^{\lfloor n/2\rfloor}, n+\lfloor\log_2(2+r)\rfloor\}.
$$

[The lower bound](geometry/Geometry/Typical.lean) excludes at most 2^⌊3D/4⌋ tables. Outside that set, D ≤ 3600 s t(n,r) holds simultaneously for all gate counts s and depths r in [the binary shape model](geometry/Geometry/Shapes.lean). [The construction](TensorLimits/Construction.lean) gives a register program of length s satisfying s t(n,r) ≤ 120 D for every table. The two circuit encodings lack a formal translation.

For rounded readings write g = d − p, e = min(b,r) and L = 1 + ⌊log₂(1+r)⌋. [The extension theorem](geometry/Geometry/Extensions.lean) gives one list with at most 19(g + p(1 + e + min(g,L))) bits of logarithmic size. It covers every partial reading with even modulus and K > 2. The list uses [signed binomial parity](TensorLimits/Rounding.lean), leaf residues modulo r+1 and [two families of faces](geometry/Geometry/RefinedFaces.lean). [The lower construction](TensorLimits/Precision.lean) gives the corresponding estimate for explicit cell arrays.

### Other entry points

| Statement | Source |
| --- | --- |
| The same asymptotic rate for rational rank and complex border rank | [Descent](geometry/Geometry/Descent.lean), [BorderGrid](geometry/Geometry/BorderGrid.lean), [PowerPadding](geometry/Geometry/PowerPadding.lean) |
| Projection and deletion with uniform dual bases, including the joint bound with numerator 2^(t−1) | [Projection](geometry/Geometry/Projection.lean) |
| Binary words on an integral polynomial image across varying characteristics, with constant 6 | [Mixed](TensorLimits/Mixed.lean), [Entropy](geometry/Geometry/Entropy.lean), [Characteristics](geometry/Geometry/Characteristics.lean) |
| One-site observations in positive-characteristic algebras | [Observations](geometry/Geometry/Observations.lean) |
| Local denominator cost of exact product readings | [Product](geometry/Geometry/Product.lean), [Cancellation](geometry/Geometry/Cancellation.lean), [Exact](geometry/Geometry/Exact.lean) |
| Arithmetic with division and quotient monomial counts | [Division](TensorLimits/Division.lean), [Binomial](geometry/Geometry/Binomial.lean) |
| Hereditary rank for n ≥ 200 and one conditional specialization step | [Walsh](geometry/Geometry/Walsh.lean), [PivotGap](geometry/Geometry/PivotGap.lean) |

## Reproduce

Use Lean 4.28.0, Lake, Bash, Python 3.9 or newer and Git. The first package uses the Lean standard library. The second imports that package by relative path and pins Mathlib to [8f9d9cff6bd728b17a24e163c9402775d9e6a365](https://github.com/leanprover-community/mathlib4/commit/8f9d9cff6bd728b17a24e163c9402775d9e6a365).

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
