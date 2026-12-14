import Binary.Normalized
import Binary.Precision
import Discovery.Selection
import Discovery.Main
import Review.Bridge
import Upper.Theorem51
import Lean.Util.CollectAxioms

/-! Inspect the model, the conclusions and their axiom dependencies. -/
open Lean

#check Discovery.Binary.normalized_window
#print axioms Discovery.Binary.normalized_window


#print Discovery.Binary.Table
#print Discovery.Binary.target
#print Discovery.Binary.Wireless
#print Discovery.Binary.feasibleBits
#print Discovery.Binary.bMin
#print Discovery.Binary.minBudget
#print Discovery.Binary.precision
#check Discovery.Binary.target_product
#check Discovery.Binary.identity_iff
#check Discovery.Binary.construction
#check Discovery.Binary.finite_converse
#check Discovery.Binary.below
#check Discovery.Binary.strict_budget
#check Discovery.Binary.minimum_upper
#check Discovery.Binary.precision_window
#check Discovery.Binary.arbitrary_size
#check Discovery.Binary.real_window
#check Discovery.Binary.integral_iff
#check Discovery.Binary.endpoint
#check Discovery.Binary.order_target
#check Discovery.Binary.order_window
#print axioms Discovery.Binary.construction
#print axioms Discovery.Binary.finite_converse
#print axioms Discovery.Binary.precision_window
#print axioms Discovery.Binary.arbitrary_size
#print axioms Discovery.Binary.endpoint
#print axioms Discovery.Binary.order_window

-- The following graph statements have explicit mathematical hypotheses.
#check Discovery.Main.bounds
#check Discovery.Main.rate
#check Discovery.Review.packed_wireless

#print Discovery.Alphabet.Wireless
#print Discovery.Upper.feasibleBits
#print Discovery.Upper.bMin
#print Discovery.Upper.minBudget
#print Discovery.Upper.precision
#print Discovery.Upper.safeConstant
#print Discovery.Upper.paperConstant
#check Discovery.Upper.construction
#check Discovery.Upper.minimum_upper
#check Discovery.Upper.geometric_upper_bound
#check Discovery.Upper.theorem_5_1
#check Discovery.Upper.real_window
#check Discovery.Upper.endpoint
#print axioms Discovery.Upper.construction
#print axioms Discovery.Upper.geometric_upper_bound
#print axioms Discovery.Upper.theorem_5_1
#print axioms Discovery.Upper.real_window
#print axioms Discovery.Upper.endpoint

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let names : List Name := [
    `Discovery.Alphabet.sphereLoss_nonneg,
    `Discovery.Alphabet.log_size,
    `Discovery.Alphabet.exists_large_code,
    `Discovery.Alphabet.positive_cap,
    `Discovery.Alphabet.cap_budget,
    `Discovery.Alphabet.upper_with_copying,
    `Discovery.Alphabet.rate_with_copying,
    `Discovery.ArithmeticBlock.simple_factorization,
    `Discovery.ArithmeticBlock.exponent_range,
    `Discovery.ArithmeticBlock.exponent_gap,
    `Discovery.ArithmeticBlock.exponent_zero_iff,
    `Discovery.ArithmeticBlock.onGrid_zpow,
    `Discovery.ArithmeticBlock.divisible_neg_zpow,
    `Discovery.ArithmeticBlock.split_exponent,
    `Discovery.ArithmeticBlock.rank_one_block,
    `Discovery.ArithmeticBlock.projected_blocks,
    `Discovery.ArithmeticBlock.frobenius_sq,
    `Discovery.ArithmeticBlock.relative_error_sq,
    `Discovery.ArithmeticBlock.alphabet_budget,
    `Discovery.ArithmeticBlock.projected_relative_error_sq,
    `Discovery.ArithmeticBlock.four_average_free,
    `Discovery.ArithmeticBlock.four_label_block,
    `Discovery.ArithmeticBlock.pack_succ,
    `Discovery.ArithmeticBlock.pack_lt,
    `Discovery.ArithmeticBlock.pack_unique,
    `Discovery.ArithmeticBlock.no_carries,
    `Discovery.ArithmeticBlock.shell_rigidity,
    `Discovery.ArithmeticBlock.shell_average_free,
    `Discovery.ArithmeticBlock.large_fiber,
    `Discovery.ArithmeticBlock.large_alphabet,
    `Discovery.ArithmeticBlock.alphabet_rate,
    `Discovery.ArithmeticBlock.arithmetic_construction,
    `Discovery.Bound.log_dimension,
    `Discovery.Bound.cut_pos,
    `Discovery.Bound.all_cuts,
    `Discovery.Bound.caps_nonneg,
    `Discovery.Bound.cut_identity,
    `Discovery.Bound.cost_lower,
    `Discovery.Boundary.overhead_nonneg,
    `Discovery.Boundary.finite_zero,
    `Discovery.Boundary.discount_places,
    `Discovery.Boundary.budget,
    `Discovery.Boundary.split,
    `Discovery.Boundary.extra_sublinear,
    `Discovery.Boundary.boundary,
    `Discovery.Boundary.rate_one,
    `Discovery.Breakpoint.two_letters,
    `Discovery.Breakpoint.pairs,
    `Discovery.Breakpoint.below,
    `Discovery.Breakpoint.matrix_iff,
    `Discovery.Contraction.precision,
    `Discovery.Contraction.tail_bound,
    `Discovery.Contraction.digit_separation,
    `Discovery.Contraction.low_loss,
    `Discovery.Contraction.disagreement_identity,
    `Discovery.Contraction.mismatch_mean,
    `Discovery.Contraction.choose_pair,
    `Discovery.Contraction.binary_entropy_bound,
    `Discovery.Contraction.kernel_lift,
    `Discovery.Contraction.modular_transfer,
    `Discovery.Contraction.matrix_bound,
    `Discovery.Contraction.energy_rescale,
    `Discovery.Contraction.rational_bound,
    `Discovery.Contraction.resampling_variance,
    `Discovery.Contraction.variance_budget,
    `Discovery.Contraction.split_product,
    `Discovery.Contraction.complex_bound,
    `Discovery.Copies.same_iff,
    `Discovery.Copies.energy,
    `Discovery.Grid.scale_lower,
    `Discovery.Grid.singleton_lower,
    `Discovery.Grid.cycle_feasible,
    `Discovery.Grid.cycle_optimum,
    `Discovery.Grid.snake_neighbour,
    `Discovery.Grid.snake_injective,
    `Discovery.Grid.snake_singleCycle,
    `Discovery.Grid.even_grid_optimum,
    `Discovery.Grid.nearest_grid,
    `Discovery.Grid.six_by_six,
    `Discovery.Grid.euclidean_lower,
    `Discovery.Grid.neighbour_price,
    `Discovery.Grid.euclidean_grid,
    `Discovery.Integral.integral_wireless,
    `Discovery.Integral.exact_wireless,
    `Discovery.Integral.integral_wireless_iff,
    `Discovery.Interpolation.degree_bound,
    `Discovery.Interpolation.evaluate,
    `Discovery.Interpolation.short_polynomial,
    `Discovery.Interpolation.test,
    `Discovery.Interpolation.field_input,
    `Discovery.Interpolation.matrix_input,
    `Discovery.Main.bounds,
    `Discovery.Main.rate,
    `Discovery.Rate.sqrt_sublinear,
    `Discovery.Rate.cost_term_limit,
    `Discovery.Rate.limit_of_finite_bounds,
    `Discovery.Rate.network_rate,
    `Discovery.Rate.discount_succ,
    `Discovery.Rate.one_error_rate,
    `Discovery.Rate.ceil_bits,
    `Discovery.Rate.upper_from_logs,
    `Discovery.Rate.bits_nonneg,
    `Discovery.Rate.bits_two_pow,
    `Discovery.Rate.rounded_network_upper,
    `Discovery.Rate.alphabetLoss_nonneg,
    `Discovery.Rate.alphabet_estimate,
    `Discovery.Rate.upper_of_construction,
    `Discovery.Rate.eventual_one_copy,
    `Discovery.Rate.polynomial_discount,
    `Discovery.Rate.network_rate_of_construction,
    `Discovery.Selection.unique_assignment,
    `Discovery.Selection.select_diagonal,
    `Discovery.Selection.zero_scores_iff,
    `Discovery.Selection.large_pattern,
    `Discovery.Selection.select_by_scores,
    `Discovery.Selection.localize_squares,
    `Discovery.Transfer.scaled_uses,
    `Discovery.Transfer.scale_product,
    `Discovery.Transfer.arithmetic_lower,
    `Discovery.Transfer.finite_cost,
    `Discovery.Alphabet.gated_product,
    `Discovery.Alphabet.wireless_of_capacity,
    `Discovery.Alphabet.capacity_of_one,
    `Discovery.Alphabet.eventual_wireless,
    `Discovery.Wires.internal_side,
    `Discovery.Wires.factor,
    `Discovery.Wires.left_uses,
    `Discovery.Wires.right_uses,
    `Discovery.Wires.expand,
    `Discovery.Wires.size_eq,
    `Discovery.Wires.one_network,
    `Discovery.Review.packed_wireless,
    `Discovery.Review.finite_converse,
    `Discovery.Review.strict_budget,
    `Discovery.Review.exact_budget_fails,
    `Discovery.Review.paired_schedules,
    `Discovery.Review.log_budget,
    `Discovery.Review.eventual_impossible,
    `Discovery.Review.uniform_lower,
    `Discovery.Review.gram_bound,
    `Discovery.Review.matrix_schedule,
    `Discovery.Review.minor_grid,
    `Discovery.Review.pack,
    `Discovery.Review.size_bound,
    `Discovery.Review.sharp_exponent,
    `Discovery.Review.strict_exponent,
    `Discovery.Review.slice,
    `Discovery.Upper.budget_window,
    `Discovery.Upper.safe_le_paper,
    `Discovery.Upper.schedule_cost,
    `Discovery.Upper.block_bounds,
    `Discovery.Upper.one_block,
    `Discovery.Upper.assemble,
    `Discovery.Upper.construction,
    `Discovery.Upper.labels,
    `Discovery.Upper.prime_supply,
    `Discovery.Upper.round_entry,
    `Discovery.Upper.minimum_upper,
    `Discovery.Upper.geometric_upper_bound,
    `Discovery.Upper.theorem_5_1,
    `Discovery.Upper.real_window,
    `Discovery.Upper.endpoint,
    `Discovery.Binary.budget_window,
    `Discovery.Binary.row_pattern,
    `Discovery.Binary.block_rows,
    `Discovery.Binary.construction,
    `Discovery.Binary.slice,
    `Discovery.Binary.below,
    `Discovery.Binary.finite_converse,
    `Discovery.Binary.strict_budget,
    `Discovery.Binary.uniform_lower,
    `Discovery.Binary.target_product,
    `Discovery.Binary.identity_target,
    `Discovery.Binary.identity_iff,
    `Discovery.Binary.exact_wireless,
    `Discovery.Binary.order_det,
    `Discovery.Binary.order_target,
    `Discovery.Binary.minimum_upper,
    `Discovery.Binary.precision_window,
    `Discovery.Binary.real_window,
    `Discovery.Binary.arbitrary_size,
    `Discovery.Binary.integral_iff,
    `Discovery.Binary.endpoint,
    `Discovery.Binary.order_window,
    `Discovery.Binary.block_bounds,
    `Discovery.Binary.schedule_cost,
    `Discovery.Binary.energy,
    `Discovery.Binary.normalized_schedule,
    `Discovery.Binary.normalized_upper,
    `Discovery.Binary.normalized_lower,
    `Discovery.Binary.normalized_window,
    `Discovery.Binary.normalized_uniform]
  let env ← getEnv
  for nm in names do
    unless env.contains nm do
      throwError "Missing public theorem {nm}"
  let (_, st) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for a in st.axioms do
    unless allowed.contains a do
      throwError "Unexpected axiom dependency {a}"
  logInfo m!"Checked {names.length} public theorems. Their joint axiom dependencies are {st.axioms}."
