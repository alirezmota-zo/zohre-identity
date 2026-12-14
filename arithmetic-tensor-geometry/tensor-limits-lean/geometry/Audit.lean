import Geometry

-- Geometry/Binomial.lean
#print axioms TensorLimits.Signatures.simplex_eq_choose
#print axioms TensorLimits.Signatures.quotient_choose

-- Geometry/Border.lean
#print axioms TensorLimits.ComplexBorder.embed_add
#print axioms TensorLimits.ComplexBorder.embed_mul
#print axioms TensorLimits.ComplexBorder.embed_dist
#print axioms TensorLimits.ComplexBorder.dense_embed
#print axioms TensorLimits.ComplexBorder.dense_parameters
#print axioms TensorLimits.ComplexBorder.continuous_synthesize
#print axioms TensorLimits.ComplexBorder.gaussian_to_complex
#print axioms TensorLimits.ComplexBorder.rational_parameters
#print axioms TensorLimits.ComplexBorder.equal_closures
#print axioms TensorLimits.ComplexBorder.scaled_distance
#print axioms TensorLimits.ComplexBorder.to_closure
#print axioms TensorLimits.ComplexBorder.of_closure
#print axioms TensorLimits.ComplexBorder.border_iff

-- Geometry/Cancellation.lean
#print axioms TensorLimits.Products.cell_card
#print axioms TensorLimits.Products.count_bound
#print axioms TensorLimits.Products.cancellation_bound
#print axioms TensorLimits.Products.shattering
#print axioms TensorLimits.Products.prediction

-- Geometry/Compression.lean
#print axioms TensorLimits.Weights.rules
#print axioms TensorLimits.Weights.sample_bound
#print axioms TensorLimits.Weights.lemma_9_2

-- Geometry/Exact.lean
#print axioms TensorLimits.Products.exact_subset
#print axioms TensorLimits.Products.corollary_9_4
#print axioms TensorLimits.Products.hard_labelling

-- Geometry/Faces.lean
#print axioms TensorLimits.Faces.sparse_faces
#print axioms TensorLimits.Faces.lemma_9_3

-- Geometry/Grid.lean
#print axioms TensorLimits.Lifts.entry_iff
#print axioms TensorLimits.Lifts.reading_iff_lift
#print axioms TensorLimits.Lifts.dyadic_iff_lift
#print axioms TensorLimits.Lifts.coupled_iff_lift
#print axioms TensorLimits.Lifts.HasLift.pad
#print axioms TensorLimits.Lifts.HasLift.positive
#print axioms TensorLimits.Lifts.exists_lift
#print axioms TensorLimits.Lifts.tableRank_hasLift
#print axioms TensorLimits.Lifts.hasLift_iff
#print axioms TensorLimits.Lifts.tableRank_power
#print axioms TensorLimits.Lifts.reading_iff_rank
#print axioms TensorLimits.Lifts.coupled_iff_rank
#print axioms TensorLimits.Lifts.count_le_budget
#print axioms TensorLimits.Lifts.coupled_minimum
#print axioms TensorLimits.Lifts.coupled_minimum_nonzero
#print axioms TensorLimits.Lifts.boundary_entry
#print axioms TensorLimits.Lifts.HasLift.restrict
#print axioms TensorLimits.Lifts.rate_pow_le_rank
#print axioms TensorLimits.Lifts.Reading.block_lower
#print axioms TensorLimits.Lifts.Coupled.block_lower
#print axioms TensorLimits.Lifts.power_has_one
#print axioms TensorLimits.Lifts.power_minimum
#print axioms TensorLimits.Lifts.minimum_rate

-- Geometry/Histories.lean
#print axioms TensorLimits.Histories.live_le
#print axioms TensorLimits.Histories.live_empty
#print axioms TensorLimits.Histories.weighted_count
#print axioms TensorLimits.Histories.sum_histories
#print axioms TensorLimits.Histories.live_count
#print axioms TensorLimits.Histories.joint_count
#print axioms TensorLimits.Histories.first_rank
#print axioms TensorLimits.Histories.sum_of_independent
#print axioms TensorLimits.Histories.sum_le_dim
#print axioms TensorLimits.Histories.heavy_span_ne_top
#print axioms TensorLimits.Histories.count_space
#print axioms TensorLimits.Histories.proper_small
#print axioms TensorLimits.Histories.transport_nonzero
#print axioms TensorLimits.Histories.fibers_equal
#print axioms TensorLimits.Histories.uniform_image
#print axioms TensorLimits.Histories.rare_basis
#print axioms TensorLimits.Histories.axis_independent
#print axioms TensorLimits.Histories.finish_mem
#print axioms TensorLimits.Histories.rank_nonincreasing
#print axioms TensorLimits.Histories.first_step
#print axioms TensorLimits.Histories.rare_step
#print axioms TensorLimits.Histories.projection_deletion_bound

-- Geometry/Lifts.lean
#print axioms TensorLimits.Lifts.cp_zero
#print axioms TensorLimits.Lifts.cp_one
#print axioms TensorLimits.Lifts.cp_slice
#print axioms TensorLimits.Lifts.cp_add
#print axioms TensorLimits.Lifts.cp_kron
#print axioms TensorLimits.Lifts.trunc_mod
#print axioms TensorLimits.Lifts.trunc_cp
#print axioms TensorLimits.Lifts.cost_formula
#print axioms TensorLimits.Lifts.integral_lift

-- Geometry/Limit.lean
#print axioms TensorLimits.Lifts.Can.add
#print axioms TensorLimits.Lifts.Can.repeat
#print axioms TensorLimits.Lifts.exists_rank
#print axioms TensorLimits.Lifts.rank_can
#print axioms TensorLimits.Lifts.Can.bound
#print axioms TensorLimits.Lifts.submultiplicative
#print axioms TensorLimits.Lifts.rate_nonneg
#print axioms TensorLimits.Lifts.rate_le_root
#print axioms TensorLimits.Lifts.rate_lt_iff
#print axioms TensorLimits.Lifts.rate_pow
#print axioms TensorLimits.Lifts.Below.eventual
#print axioms TensorLimits.Lifts.tendsto_root

-- Geometry/Normalize.lean
#print axioms TensorLimits.Normalize.local_iff
#print axioms TensorLimits.Normalize.residue
#print axioms TensorLimits.Normalize.compare
#print axioms TensorLimits.Normalize.pivot_aux
#print axioms TensorLimits.Normalize.normalize_local
#print axioms TensorLimits.Normalize.normalize

-- Geometry/Product.lean
#print axioms TensorLimits.Products.scaled_rules
#print axioms TensorLimits.Products.constant
#print axioms TensorLimits.Products.linear
#print axioms TensorLimits.Products.degree_one
#print axioms TensorLimits.Products.product_local
#print axioms TensorLimits.Products.truncate
#print axioms TensorLimits.Products.parity_of_agree
#print axioms TensorLimits.Products.sum_weighted
#print axioms TensorLimits.Products.sum_agree
#print axioms TensorLimits.Products.normalized_bound

-- Geometry/Profiles.lean
#print axioms TensorLimits.Products.size_le
#print axioms TensorLimits.Products.mem_profiles
#print axioms TensorLimits.Products.profile_card
#print axioms TensorLimits.Products.profile_log
#print axioms TensorLimits.Products.union_bound

-- Geometry/Rates.lean
#print axioms TensorLimits.Lifts.CP.pullback
#print axioms TensorLimits.Lifts.power_add
#print axioms TensorLimits.Lifts.power_mul
#print axioms TensorLimits.Lifts.cost_le
#print axioms TensorLimits.Lifts.cost_rate
#print axioms TensorLimits.Lifts.axis_fintype
#print axioms TensorLimits.Lifts.below_pow

-- Geometry/Tails.lean
#print axioms TensorLimits.Tails.score_eq
#print axioms TensorLimits.Tails.exponential_moment
#print axioms TensorLimits.Tails.mem_ball
#print axioms TensorLimits.Tails.chernoff
#print axioms TensorLimits.Tails.two_point
#print axioms TensorLimits.Tails.hamming_tail
#print axioms TensorLimits.Tails.mem_covered
#print axioms TensorLimits.Tails.union_tail
#print axioms TensorLimits.Tails.record_bound
#print axioms TensorLimits.Tails.exists_hard

-- Geometry/Weights.lean
#print axioms TensorLimits.Weights.empty
#print axioms TensorLimits.Weights.add
#print axioms TensorLimits.Weights.step
#print axioms TensorLimits.Weights.mem_exps
#print axioms TensorLimits.Weights.weighted_count
#print axioms TensorLimits.Weights.compression
