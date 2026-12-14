# Statement coverage

The rows follow the numbered results of the uploaded manuscript. **Proved** means the indicated formulation is derived in Lean. **Conditional** identifies a reduction with named mathematical inputs. **Partial** marks supporting results with a missing implication or conclusion. **Open here** means this package contains no proof of the statement. These descriptions concern only this codebase.

Names below omit the common namespace `TensorLimits`. See [the declarations](reports/statements.txt) for representative types.

| Result | Status | Scope and remaining obligations |
| --- | --- | --- |
| Lemma 2.1 | Conditional | `Persistence.persistence` and `coupled_persistence` transfer a finite test to delayed subarrays. Rational exponents and twice-integral accuracy are used. The external spectral and flux test `FiniteTest` remains a hypothesis. `ComplexBorder.border_iff` proves the closure interpretation of Gaussian approximants. |
| Theorem 2.2 | Conditional | `Blocks.power_block_obstruction` uses the per-base asymptotic input `FixedPowerBound`. The finite witness estimate and the proof that witnesses escape every fixed list are in `witness_of_quadratic` and `witness_escape`. The imported asymptotic rank inequality is outside this package. |
| Corollary 2.3 | Conditional | `Persistence.dyadic_bounds` gives both bounds under the explicit catalogue, slot, inclusion, fixed-base and finite-test hypotheses. An instantiation with the companion paper's construction is missing. |
| Theorem 2.4 | Partial | `Blocks.controlled_catalogue` batches certified powers with a bounded remainder and proves the finite upper estimate. The search algorithm, eventual success, entry time and full asymptotic statement remain. |
| Proposition 3.1 | Partial | `Lifts.integral_lift`, `tendsto_root` and `rate_pow` prove (3.1), existence of the rational limit as an infimum, and its invariance for every positive power of an integer modulus. The equality with the border limit and both bounds on α remain. |
| Theorem 3.2 | Partial | `Lifts.coupled_minimum_nonzero`, `Coupled.block_lower`, `power_minimum` and `minimum_rate` handle exact grid readings and power restrictions. Exponent selection, padding, uniformity over growing q, border descent and computation time remain. |
| Theorem 4.1 | Partial | `Obstruction.collection_I`, `collection_II`, `unrestricted_I` and `unrestricted_II` derive the exclusions from projected witnesses with explicit degree, divisibility and size conditions. The simultaneous kernel, closure, witness existence, lattice reduction, search and bit complexity remain. |
| Corollary 4.2 | Partial | `Obstruction.listed_coordinate` handles residual coordinate arithmetic. The construction and partial agreement argument remain. |
| Corollary 4.3 | Partial | `Obstruction.missed_tests` establishes the fallback numerical inequality. Uniform deterministic selection remains. |
| Theorem 5.1 | Partial | The finite projection lemma below is available. The flattening rank bounds, basis changes, encoding and final capacity law remain. |
| Corollary 5.2 | Open here | Requires the full capacity theorem and the matching lower bound. |
| Lemma 5.3 | Proved for abstract slices | `Histories.projection_deletion_bound` proves a finite count for uniform independent changes of basis with a separating family of slices and the two stated kernel conditions. The estimate uses 2^(t−1) in place of 2^t. Construction of the maps from a tensor-product basis is not included. |
| Theorem 6.1 | Open here | The full cut-rank parametrisation and count over characteristics remain. |
| Lemma 6.2 | Partial | `Signatures.signature_bound`, `strict_count` and `mixed_count` handle low-degree signatures and distinct subset sums. The substitution and height estimates needed to reach the general polynomial-map bound remain. |
| Corollary 6.3 | Open here | The reduction through minors and the general union bound remain. |
| Theorem 7.1 | Open here | The capacity estimate across independent readout parameters remains. |
| Lemma 7.2 | Partial | `LocalRatios.module_of_digits` recovers the module given pivot data. `RatioDegree.ratio_tests` gives degree bounds for triangular digit polynomials. The extraction uses divided falling factorials. Constructing pivots from minors, bounding the sign patterns and the description length remain. |
| Proposition 8.1 | Conditional | `Simulation.fixed_predictor` fixes a coin tape by averaging and compiles Boolean register gates to exact arithmetic at cost at most three per gate. A time-bounded Turing machine to Boolean program simulation and the asymptotic time corollary remain external. |
| Theorem 8.2 | Partial | `Tails.record_bound` and `exists_hard` give a finite tail bound and target existence for a supplied prediction class. The effective extension lists, space bound, simultaneous selection and matching upper bound remain. |
| Lemma 8.3 | Open here | The basis selection theorem, lattice covolume estimate and space accounting remain. |
| Theorem 8.4 | Open here | The combined deterministic selection with Boolean predictors remains. |
| Theorem 9.1 | Partial | `Depth.Expr.compile_of_record`, `masked_polynomials`, `compile_wdeg` and the next two lemmas supply local arithmetic and two counting steps. A general DAG assignment to a bounded record with the stated local charges, and the full count over records, remain. |
| Lemma 9.2 | Proved | `Weights.lemma_9_2` handles real weights, rational polynomial expressions and finite output coordinates on an arbitrary parameter domain. It uses integer dependence and a finite geometric sum. |
| Lemma 9.3 | Proved | `Faces.sparse_faces` and `lemma_9_3` handle arbitrary finite lists in real dimension d, including d = 0. |
| Corollary 9.4 | Proved for integer budgets | `Products.corollary_9_4` and `hard_labelling` give an explicit bound and its shattering consequence. The local condition is on every product entry. `Products.prediction` also bounds approximation by complete parity words. |
| Theorem 9.5 | Partial | `Seeds.parity_gate_upper` proves a finite all-table construction with a cost formula for the selectors and a tree depth bound. Generic register compilation and the typical lower bound remain. |
| Corollary 9.6 | Partial | `Seeds.parity_capacity_lower` gives the masked construction and the lower estimate with constant 21. The full graph upper estimate remains. |
| Theorem 9.7 | Partial | Effective grid, rounded parity and masked constructions are available. The common extension lists, full counting and general matching bounds remain. |
| Theorem 10.1 | Partial | `Depth.Expr.effective_grid` and `rounded_congruence` prove the local reductions. The generic finite tail bound is in `Tails`. The uniform class counts, hard family, matching agreement upper bounds and complexity estimates remain. |
| Theorem 10.2 | Partial | Local prime arithmetic and two-place reduction are available. The simultaneous odd-modulus bounds and time theorem remain. |
| Theorem 11.1 | Partial | `Division.two_places` handles legal shared register programs with leaf encodings and depth hypotheses, cost of fraction clearing, the smaller grid and degree-2r quotient approximation. `Signatures.quotient_choose` proves the binomial signature bound given weighted rational functions and their residues. The uniform record enumeration, asymptotics and deterministic selection are missing. |
| Theorem 12.1 | Conditional decoding only | `Decode.System.reading_from_leading` supplies descent and full-cube reconstruction under explicit leading-matrix and spacing hypotheses. Constructing these matrices and the nonscalar circuit with the claimed budgets remains. |
| Lemma 12.2 | Open here | The Walsh and carry argument for hereditary rank remains. |
| Lemma 12.3 | Open here | The simultaneous interpolation construction and probabilistic estimates remain. |
| Theorem 12.4 | Partial | `Scores.maximum_score`, `increment_bound`, `spacing` and the decoder give the sharp binary tree score, attainment, adjacent levels and part of reconstruction. The interpolation inputs, coefficient control and full circuit bounds remain. |
