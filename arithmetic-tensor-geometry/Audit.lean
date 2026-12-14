import Upper.Theorem51
import Lean.Util.CollectAxioms

/-! Inspect the model, the conclusions and their axiom dependencies. -/
open Lean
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
    `Discovery.Integral.integral_wireless,
    `Discovery.Integral.exact_wireless,
    `Discovery.Integral.integral_wireless_iff,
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
    `Discovery.Alphabet.gated_product,
    `Discovery.Alphabet.wireless_of_capacity,
    `Discovery.Alphabet.capacity_of_one,
    `Discovery.Alphabet.eventual_wireless,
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
    `Discovery.Upper.endpoint]
  let env ← getEnv
  for nm in names do
    unless env.contains nm do
      throwError "Missing public theorem {nm}"
  let (_, st) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for a in st.axioms do
    unless allowed.contains a do
      throwError "Unexpected axiom dependency {a}"
  logInfo m!"Checked {names.length} public theorems. Their joint axiom dependencies are {st.axioms}."
