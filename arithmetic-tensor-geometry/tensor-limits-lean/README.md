# Integral lifts and the cost of modular computation

**Ali Reza Motavalli MBBS MA MSc MHPE**  
Lean 4 sources accompanying the manuscript dated 15 December 2026

**Partial formalisation.** [Coverage](COVERAGE.md) lists all 35 numbered results. Sixteen have proofs of the indicated formulations. The other 19 are conditional or partial. The 1,925 public theorems and lemmas include intermediate steps.

The input is the 39-page file `Tensor-Limits.pdf` with SHA-256
`2b6f0001e319a0c677f17c4f0927fea6bc269f1853845274a41a97e70c941718`.

## Results in this revision

The following are finite Lean statements. Each linked file contains the definitions or proofs, and [the statement report](reports/statements.txt) prints the types of 239 selected declarations. The [coverage table](COVERAGE.md) lists the missing parts of the manuscript separately.

### A one-copy rank saving proves Theorem 2.2

Every rational cube of side $d\ge 2$ has rank strictly below $d^2$. A zero line saves a term in the ordinary slicing bound. Otherwise choose a slice and a rational linear functional nonzero on every row of that slice. For each row position, subtract multiples of its chosen row from all the other slices until the residual rows lie in the kernel of the functional. The chosen rows and all their multiples cost $d$ products in total. The remaining $d-1$ slices each need at most $d-1$ products.

The [strict rank bound](geometry/Geometry/BlockStrict.lean) gives a direct proof of [Theorem 2.2](geometry/Geometry/BlockTheorem.lean). If $r=\max(1,R(S))$, then $m\ge Dr$ implies $D R(S^{\otimes m})\le d^{2m}$. This follows from $mr^m\le r(r+1)^m$ and $r+1\le d^2$. Taking a maximum of the resulting thresholds on a finite catalogue prefix is sufficient. The proof also gives the [upper bound in Corollary 2.3](geometry/Geometry/BlockDyadic.lean) for an explicit catalogue. It gives no uniform power saving for the varying bases in Theorem 2.4.

### A common squaring chain proves Theorem 12.4

Write $L=\lfloor\log_2 n\rfloor+9$. For each integer modulus $w\ge 2$, real $K\ge256$, $n\ge200$ and integer target table, [the shared circuit](geometry/Geometry/ChainTheorem.lean) gives
$$
r\le 1100L,\qquad b\le C_{w,K}2^nL^5.
$$

The proof [pairs identical interpolation vectors](geometry/Geometry/ChainSelect.lean) in the linear forms at levels $2j+1$ and $2j+2$. For a group with positive tag weight $l$, the decoder selects height $2j+1+\lceil\log_2 l\rceil$. The two levels contributing to the leading term therefore carry a common vector. A [finite-difference calculation](geometry/Geometry/ChainDual.lean) recovers the earlier interpolation matrix up to positive row factors. The empty tag is handled separately. This enables the use of Lemma 12.3 without a new random interpolation argument. The [circuit model](geometry/Geometry/ChainCost.lean) charges every multiplication of two available affine combinations and retains its result for subsequent gates.

### From prediction time to arithmetic cost

[Proposition 8.1](geometry/Geometry/MachineObstruction.lean) starts with a finite-state machine whose heads move at most one cell per step. A [recursive simulation](geometry/Geometry/MachineSimulation.lean) routes windows of tape symbols to the two half-length runs. At each scale the total routing cost is linear in time. Fixing a random tape with at least the average success and compiling the Boolean gates gives an arithmetic predictor with at most $C t\lfloor\log_2 t\rfloor$ gates. The constant depends on the machine. The [expected-time argument](geometry/Geometry/MachineExpected.lean) uses half the original advantage after truncation.

### Boolean prediction at every advantage

For $D=2^n$, $m=\eta^2 D$ and $S=\max(1,m/\log_2(n+m))$, the [random-table part of Theorem 8.4](geometry/Geometry/FibreTheorem.lean) gives
$$
S/28\le C_T(\eta)\le 10^7S
$$
simultaneously for $0<\eta\le 1/2$. The exceptional fraction is at most $1/(1+\lfloor\log_2 n\rfloor)$ for $\lfloor\log_2 n\rfloor\ge128$. The threshold is asymptotic. The upper witnesses use AND, OR and NOT. The lower estimate even permits every binary gate.

The two predictors use [fibre majorities](geometry/Geometry/FibreMajority.lean) and [signed coordinates](geometry/Geometry/FibreLiteral.lean). For the latter a [product of linear weights](geometry/Geometry/SignMixture.lean) over independent signs has mean one. Orthogonality bounds the mixed second moments by one, so a large mixture forces some coordinate to predict well. The [integer selector](geometry/Geometry/FibreSelected.lean) searches for a qualifying table. Its [work bounds](geometry/Geometry/FibreWork.lean) count table–circuit tests and recursive wire visits. The implementation enumerates lists, and the proofs do not bound its working space or the bit cost of enumeration. The full joint selection claim in Theorem 8.4 remains open.

### One description for every row subset

[Lemma 7.2](geometry/Geometry/RatioModules.lean) works for an arbitrary rational matrix $V$ of size $r$ by $s$, prime $p$ and exponent $a$. A single bit string determines, for every subset $I$ of rows, the reduction modulo $p^a$ of the vectors in the rational column space of $V_I$ that are integral at $p$. The length is at most

$$
rs\left(3(r+s+1)^2+2r+a+(\lfloor\log_2 p\rfloor+1)(a+1)+4\right).
$$

The input entries can have arbitrarily large numerators and denominators. The encoder and decoder in `RatioModules.lemma_7_2` are existential. The proof uses [products of nonvanishing minors](geometry/Geometry/RatioSupport.lean) to distinguish zero patterns. On each pattern, [polynomial tests](geometry/Geometry/RatioFamily.lean) share a denominator at each evaluation point. This permits the [linear independence argument](geometry/Geometry/RatioRank.lean) after division by a coefficient of least local valuation. [Pivot selection](geometry/Geometry/RatioPivot.lean) converts these data into the claimed modules.

The [packing bound](geometry/Geometry/MaskRational.lean) for one row set also improves the estimate used in the manuscript. For a fixed rational matrix with $s$ columns, at most $3^s$ distinct binary words on a fixed row set can have rational witnesses within $1/8$ in the sup norm. The manuscript uses $4^s$ at $1/128$. To see why the denominator disappears, take a common positive denominator $Q$ for a finite collection of witnesses. Pack ordered lists of $j$ words in base three modulo $Q3^j$. The projected module bound gives $n^j\le (Q3^j)^s$ for every $j$, where $n$ is the number of words. This forces $n\le 3^s$. The statement does not bound the number of lists as the matrix varies.

For Theorem 7.1, [the real case](geometry/Geometry/MaskReal.lean) gives a single rational approximant with all cut ranks at most $s$ when $4\log_2(2+s)\le\log_2 w$ and $2M(1+b/\log_2 w)\le s$. For the modular case, [the column count](geometry/Geometry/MaskEstimate.lean) allows the matrix and the perturbation polynomials to vary with the table. Fix the masks of $n$ columns, an integer accuracy exponent $d\ge 8$, a grid exponent $b$ and a modulus $w\ge 2$. Put $D=\max(d,\lfloor\log_2 w\rfloor)$. With the [auxiliary modulus](geometry/Geometry/MaskLengths.lean) $m$ and the [joint code length](geometry/Geometry/MaskCode.lean) $W$, the base-two logarithm of the number of distinct arrays satisfying `Observable` is at most

$$
W(r,s,m)+\left\lfloor\frac{12(b+D)sn}{D}\right\rfloor+1.
$$

This is a count for a prescribed collection of masks. The full capacity theorem still needs the structural and reconstruction steps listed in [Coverage](COVERAGE.md).

### A single cubic tensor for every bit order

For n ≥ 8 set N = 2^n. The support `Selection.hardSupport` has exactly N³/4 positions. Permute the 3n input bits in any order and split them into three blocks of n bits each. For every positive q set h = q + 3n. A sum of M rational products on the 2^−b output grid, read modulo 2^q to accuracy 2^−h, satisfies

$$
N^2 h < 2048 M (b+h).
$$

The same tensor has an exact representation using N² products at b = 0. The [selection proof](geometry/Geometry/Selection.lean) also treats independent moduli and tolerances. See `hardSupport_size`, `hard_independent` and `hard_coupled_window`. The proof searches a finite space of coefficient vectors. Its search can take doubly exponential time in N³. The [complex closure argument](geometry/Geometry/BorderSelection.lean) proves the same estimates for border readings. For arbitrary integer modulus w ≥ 2 and real K ≥ 256, [the independent estimate](geometry/Geometry/BorderSelectionReal.lean) gives
$$
M(1+b/H)>N^2/2304,\qquad H=\max(\log_2 K,\log_2 w).
$$

These are complete readings. The faster coefficient search and the partial-agreement estimates in the paper remain open in this implementation.

### Interpolation and the cost of nonscalar multiplication

[Theorem 12.1](geometry/Geometry/WalshTheorem.lean) covers both estimates for every integer target, with a final free dyadic scaling of the integer circuit output. For n ≥ 200, write L = ⌊log₂ n⌋ + 9 and J = ⌊log₂ ⌊log₂ n⌋⌋ + 5. The theorem supplies a precision b and multiplication count r with

$$
b \le C 2^n L^3,\qquad r\le 256 L J.
$$

For a prescribed b with b n² ≥ 2^n, it gives r(1+b) ≤ A L J(1+b) + 2048 C 2^n L⁴. The constants A and C depend only on w and K. The proof joins the [shared interpolation matrices](geometry/Geometry/BlockDepthFull.lean), [coefficient calculation](geometry/Geometry/WalshDecodeProduct.lean), [complete reading](geometry/Geometry/WalshDecodeReading.lean) and [row selection](geometry/Geometry/RowSwitch.lean). Each internal node of the row selector uses two products. The same powered forms serve every row.

### Integral lifts and cut ranks

[Catalogue.prescribed_family](geometry/Geometry/CatalogueLaw.lean) gives the two lift exponents for 1 < a ≤ α. The [controlled construction](geometry/Geometry/ControlledCost.lean) in Section 2 has explicit hypotheses for the external upper estimate and geometric test. The scalar term count in [ControlledWork](geometry/Geometry/ControlledWork.lean) leaves the full bit-time claim open.

The [pointwise cut estimates](geometry/Geometry/ErrorMinorTensor.lean) and [squared-error cut estimate](geometry/Geometry/RMSCut.lean) use complex closure. The global counts in Sections 5 and 6 require additional proofs.

### Arithmetic circuits

For d vertices, p parameter leaves and total charge at most S, the [graph bound](geometry/Geometry/GraphBound.lean) gives at most 2^(6d+8p+5S) parity words. The [circuit equations](TensorLimits/Expansion.lean) allow repeated inputs and shared subexpressions. The [sparse face bound](geometry/Geometry/Faces.lean) uses at most 5d bits per active set. It encodes the sum of independent tight normals by a signed unary code.

For n ≥ 2 and D = 2^n, put

$$
t(n,r) = \min\{2^{\lfloor n/2\rfloor}, n+\lfloor\log_2(2+r)\rfloor\}.
$$

[Theorem 9.5](geometry/Geometry/RegisterCompiler.lean) uses a single circuit class. For every table and depth, its least positive size s satisfies s t(n,r) ≤ 121 D. Outside a set of at most 2^⌊3D/4⌋ tables, D ≤ 3600 s t(n,r) holds simultaneously for all depths.

[Corollary 9.6](geometry/Geometry/SeedGraphParity.lean) and [Theorem 9.7](geometry/Geometry/RealDigits.lean) attain the maxima on fixed masked graphs. The graph is fixed while its leaf assignments vary. The extremum over graphs is taken afterwards.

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
| Hereditary rank and simultaneous interpolation for n ≥ 200 | [Walsh](geometry/Geometry/Walsh.lean), [BlockDepthFull](geometry/Geometry/BlockDepthFull.lean) |
| One bounded column set for all primes | [LocalBound](geometry/Geometry/LocalBound.lean), [LocalSelection](geometry/Geometry/LocalSelection.lean) |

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

The check script regenerates the module imports and axiom queries from the source files, then checks the reports for unexpected dependencies. The reports cover public declarations introduced with `theorem` and `lemma`. Private lemmas used by those results are reached through the dependency traversal. An axiom report does not rule out a strong hypothesis in a theorem's type. For example, the lower estimate in `Controlled.exhaustive_window` explicitly accepts `FiniteTest`.

- [Standard-library dependencies](reports/stdlib-axioms.txt)
- [Mathlib-dependent proofs](reports/geometry-axioms.txt)
- [Statement queries](geometry/Statements.lean)

## Contributions

Ali Reza Motavalli conceived the research programme. ChatGPT (OpenAI) developed the arguments and prepared the manuscript and this Lean implementation.
