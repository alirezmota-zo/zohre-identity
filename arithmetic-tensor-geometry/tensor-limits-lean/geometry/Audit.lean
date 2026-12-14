import Geometry

-- Geometry/ActiveRecords.lean
#print axioms TensorLimits.GraphCount.normal_radius
#print axioms TensorLimits.GraphCount.normal_val
#print axioms TensorLimits.GraphCount.same_t
#print axioms TensorLimits.GraphCount.same_threshold
#print axioms TensorLimits.GraphCount.admissible
#print axioms TensorLimits.GraphCount.mem_face
#print axioms TensorLimits.GraphCount.face_tags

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

-- Geometry/BorderGrid.lean
#print axioms TensorLimits.Lifts.borderReading_iff
#print axioms TensorLimits.Lifts.HasBorder.pad
#print axioms TensorLimits.Lifts.HasBorder.zero
#print axioms TensorLimits.Lifts.BorderLift.pad
#print axioms TensorLimits.Lifts.BorderLift.positive
#print axioms TensorLimits.Lifts.HasBorder.restrict
#print axioms TensorLimits.Lifts.BorderLift.restrict
#print axioms TensorLimits.Lifts.border_table_exists
#print axioms TensorLimits.Lifts.borderTable_lift
#print axioms TensorLimits.Lifts.borderLift_iff
#print axioms TensorLimits.Lifts.borderTable_power
#print axioms TensorLimits.Lifts.borderCoupled_iff
#print axioms TensorLimits.Lifts.border_minimum
#print axioms TensorLimits.Lifts.border_minimum_nonzero
#print axioms TensorLimits.Lifts.BorderReading.block_lower
#print axioms TensorLimits.Lifts.BorderCoupled.block_lower

-- Geometry/Cancellation.lean
#print axioms TensorLimits.Products.cell_card
#print axioms TensorLimits.Products.count_bound
#print axioms TensorLimits.Products.cancellation_bound
#print axioms TensorLimits.Products.shattering
#print axioms TensorLimits.Products.prediction

-- Geometry/CertifiedFamily.lean
#print axioms TensorLimits.Lifts.absorb_loss
#print axioms TensorLimits.Lifts.certified_lower
#print axioms TensorLimits.Lifts.certified_coupled

-- Geometry/Characteristics.lean
#print axioms TensorLimits.Mixed.locus_count
#print axioms TensorLimits.Mixed.lemma_6_2

-- Geometry/Charge.lean
#print axioms TensorLimits.Charge.bits_bound
#print axioms TensorLimits.Charge.codes

-- Geometry/Compression.lean
#print axioms TensorLimits.Weights.rules
#print axioms TensorLimits.Weights.sample_bound
#print axioms TensorLimits.Weights.lemma_9_2

-- Geometry/CompressionRecords.lean
#print axioms TensorLimits.GraphCount.same_flags
#print axioms TensorLimits.GraphCount.active_mod
#print axioms TensorLimits.GraphCount.shallow
#print axioms TensorLimits.GraphCount.stable
#print axioms TensorLimits.GraphCount.header_card
#print axioms TensorLimits.GraphCount.compress

-- Geometry/DegreeCount.lean
#print axioms TensorLimits.GraphCount.smaller
#print axioms TensorLimits.GraphCount.not_leaf
#print axioms TensorLimits.GraphCount.before_card
#print axioms TensorLimits.GraphCount.tree_value
#print axioms TensorLimits.GraphCount.polynomial_value
#print axioms TensorLimits.GraphCount.degree_append
#print axioms TensorLimits.GraphCount.tree_degree
#print axioms TensorLimits.GraphCount.internal_degree
#print axioms TensorLimits.GraphCount.polynomial_degree
#print axioms TensorLimits.GraphCount.degree_count
#print axioms TensorLimits.GraphCount.degree_readings

-- Geometry/Descent.lean
#print axioms TensorLimits.Lifts.scalar_descent
#print axioms TensorLimits.Lifts.finite_degree_descent
#print axioms TensorLimits.Lifts.dense_liftG
#print axioms TensorLimits.Lifts.gaussian_closure
#print axioms TensorLimits.Lifts.powerC_cast
#print axioms TensorLimits.Lifts.entry_of_power
#print axioms TensorLimits.Lifts.small_span
#print axioms TensorLimits.Lifts.symmetric_span
#print axioms TensorLimits.Lifts.gaussian_power
#print axioms TensorLimits.Lifts.sum_gc
#print axioms TensorLimits.Lifts.border_descent
#print axioms TensorLimits.Lifts.CP.hasBorder
#print axioms TensorLimits.Lifts.Cong.tensorPowers
#print axioms TensorLimits.Lifts.CanBorder.strict
#print axioms TensorLimits.Lifts.border_exists
#print axioms TensorLimits.Lifts.border_can
#print axioms TensorLimits.Lifts.CanBorder.bound
#print axioms TensorLimits.Lifts.border_le_lift
#print axioms TensorLimits.Lifts.borderRoot_le_root
#print axioms TensorLimits.Lifts.rate_le_borderRoot
#print axioms TensorLimits.Lifts.tendsto_borderRoot
#print axioms TensorLimits.Lifts.borderRoot_pow
#print axioms TensorLimits.Lifts.finite_degree_power
#print axioms TensorLimits.Lifts.rate_pow_le_borderRank

-- Geometry/Entropy.lean
#print axioms TensorLimits.Entropy.simplex_exp
#print axioms TensorLimits.Entropy.absorb
#print axioms TensorLimits.Entropy.subset_bits
#print axioms TensorLimits.Entropy.word_count
#print axioms TensorLimits.Entropy.log_words

-- Geometry/Exact.lean
#print axioms TensorLimits.Products.exact_subset
#print axioms TensorLimits.Products.corollary_9_4
#print axioms TensorLimits.Products.hard_labelling

-- Geometry/Exponent.lean
#print axioms TensorLimits.Extremal.asInt_cast
#print axioms TensorLimits.Extremal.digits_power
#print axioms TensorLimits.Extremal.cp_sum
#print axioms TensorLimits.Extremal.cp_pad
#print axioms TensorLimits.Extremal.sq_zero
#print axioms TensorLimits.Extremal.exact_supply
#print axioms TensorLimits.Extremal.cheap_of_rate
#print axioms TensorLimits.Extremal.enough_copies
#print axioms TensorLimits.Extremal.common_threshold
#print axioms TensorLimits.Extremal.finite_supply
#print axioms TensorLimits.Extremal.rate_witness
#print axioms TensorLimits.Extremal.d_gt_one
#print axioms TensorLimits.Extremal.exponent_le
#print axioms TensorLimits.Extremal.le_exponent
#print axioms TensorLimits.Extremal.exponent_bounded
#print axioms TensorLimits.Extremal.rate_mod_le_zero
#print axioms TensorLimits.Extremal.alpha_le_beta
#print axioms TensorLimits.Extremal.below_of_real
#print axioms TensorLimits.Extremal.gamma_le_alpha
#print axioms TensorLimits.Extremal.extremal_bounds

-- Geometry/Extensions.lean
#print axioms TensorLimits.GraphCount.covers
#print axioms TensorLimits.GraphCount.extension_bound
#print axioms TensorLimits.GraphCount.partial_shattering
#print axioms TensorLimits.GraphCount.listBits_le

-- Geometry/Faces.lean
#print axioms TensorLimits.Faces.sparse_faces
#print axioms TensorLimits.Faces.lemma_9_3

-- Geometry/FixedGraph.lean
#print axioms TensorLimits.GraphCount.depth_subset
#print axioms TensorLimits.GraphCount.corollary_9_6_upper
#print axioms TensorLimits.GraphCount.shattering_bound

-- Geometry/GraphBound.lean
#print axioms TensorLimits.GraphCount.split_count
#print axioms TensorLimits.GraphCount.records_count
#print axioms TensorLimits.GraphCount.bits_mono
#print axioms TensorLimits.GraphCount.within_iff
#print axioms TensorLimits.GraphCount.theorem_9_1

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

-- Geometry/Interpolation.lean
#print axioms TensorLimits.Interpolation.Deep.add
#print axioms TensorLimits.Interpolation.Deep.sub
#print axioms TensorLimits.Interpolation.Deep.scale
#print axioms TensorLimits.Interpolation.Deep.weaken
#print axioms TensorLimits.Interpolation.small_den
#print axioms TensorLimits.Interpolation.Deep.cancel
#print axioms TensorLimits.Interpolation.few_values
#print axioms TensorLimits.Interpolation.at_place
#print axioms TensorLimits.Interpolation.cross_count
#print axioms TensorLimits.Interpolation.transition
#print axioms TensorLimits.Interpolation.polynomial_count
#print axioms TensorLimits.Interpolation.simultaneous

-- Geometry/Isolation.lean
#print axioms TensorLimits.Isolation.right_bound
#print axioms TensorLimits.Isolation.left_bound
#print axioms TensorLimits.Isolation.same_draw
#print axioms TensorLimits.Isolation.near_count
#print axioms TensorLimits.Isolation.fiber_count
#print axioms TensorLimits.Isolation.update_value
#print axioms TensorLimits.Isolation.fails_count
#print axioms TensorLimits.Isolation.isolate
#print axioms TensorLimits.Isolation.slope_range
#print axioms TensorLimits.Isolation.exchange
#print axioms TensorLimits.Isolation.isolate_exchanges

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

-- Geometry/MinorDepth.lean
#print axioms TensorLimits.Interpolation.odd_det
#print axioms TensorLimits.Interpolation.shallow_scaled
#print axioms TensorLimits.Interpolation.expand_det
#print axioms TensorLimits.Interpolation.deep_right
#print axioms TensorLimits.Interpolation.deep_left
#print axioms TensorLimits.Interpolation.transfer_minor
#print axioms TensorLimits.Interpolation.witness_minor

-- Geometry/MinorDraw.lean
#print axioms TensorLimits.Interpolation.diag_linear
#print axioms TensorLimits.Interpolation.entry_linear
#print axioms TensorLimits.Interpolation.det_degree
#print axioms TensorLimits.Interpolation.select_minors

-- Geometry/Normalize.lean
#print axioms TensorLimits.Normalize.local_iff
#print axioms TensorLimits.Normalize.residue
#print axioms TensorLimits.Normalize.compare
#print axioms TensorLimits.Normalize.pivot_aux
#print axioms TensorLimits.Normalize.normalize_local
#print axioms TensorLimits.Normalize.normalize

-- Geometry/Observations.lean
#print axioms TensorLimits.Observations.value_cons
#print axioms TensorLimits.Observations.value_append
#print axioms TensorLimits.Observations.value_neg
#print axioms TensorLimits.Observations.weight_add
#print axioms TensorLimits.Observations.value_times
#print axioms TensorLimits.Observations.value_mul
#print axioms TensorLimits.Observations.by_coeff
#print axioms TensorLimits.Observations.value_zero
#print axioms TensorLimits.Observations.specialize
#print axioms TensorLimits.Observations.value_mem
#print axioms TensorLimits.Observations.total_sum
#print axioms TensorLimits.Observations.atom_small
#print axioms TensorLimits.Observations.value_atom
#print axioms TensorLimits.Observations.combine_small
#print axioms TensorLimits.Observations.value_combine
#print axioms TensorLimits.Observations.observation_small
#print axioms TensorLimits.Observations.observation_bound
#print axioms TensorLimits.Observations.contraction
#print axioms TensorLimits.Observations.read_basis
#print axioms TensorLimits.Observations.read_product
#print axioms TensorLimits.Observations.read_assignment
#print axioms TensorLimits.Observations.unit_map
#print axioms TensorLimits.Observations.unit_mem
#print axioms TensorLimits.Observations.exceptional
#print axioms TensorLimits.Observations.regular_const
#print axioms TensorLimits.Observations.regular_add
#print axioms TensorLimits.Observations.regular_sub
#print axioms TensorLimits.Observations.regular_mul
#print axioms TensorLimits.Observations.regular_prod
#print axioms TensorLimits.Observations.regular_altered
#print axioms TensorLimits.Observations.run_regular
#print axioms TensorLimits.Observations.run_value
#print axioms TensorLimits.Observations.run_int
#print axioms TensorLimits.Observations.altered_mem
#print axioms TensorLimits.Observations.base_change
#print axioms TensorLimits.Observations.arbitrary_field
#print axioms TensorLimits.Observations.observation_bits
#print axioms TensorLimits.Observations.realized_bound
#print axioms TensorLimits.Observations.all_centres

-- Geometry/PivotDepth.lean
#print axioms TensorLimits.Interpolation.deep_zero
#print axioms TensorLimits.Interpolation.Deep.isLocal
#print axioms TensorLimits.Interpolation.MatLocal.mul
#print axioms TensorLimits.Interpolation.MatDeep.mul_left
#print axioms TensorLimits.Interpolation.MatDeep.mul_right
#print axioms TensorLimits.Interpolation.MatDeep.shift
#print axioms TensorLimits.Interpolation.picker_local
#print axioms TensorLimits.Interpolation.cramer_close
#print axioms TensorLimits.Interpolation.pivot_witness

-- Geometry/PivotGap.lean
#print axioms TensorLimits.Interpolation.high_ratio
#print axioms TensorLimits.Interpolation.loads_le
#print axioms TensorLimits.Interpolation.loads_diff
#print axioms TensorLimits.Interpolation.pow_sum
#print axioms TensorLimits.Interpolation.weighted_det
#print axioms TensorLimits.Interpolation.choose_basis
#print axioms TensorLimits.Interpolation.charge_bound
#print axioms TensorLimits.Interpolation.scale_inverse
#print axioms TensorLimits.Interpolation.diagonal_value
#print axioms TensorLimits.Interpolation.specialized_minor
#print axioms TensorLimits.Interpolation.simultaneous_projected

-- Geometry/PowerCost.lean
#print axioms TensorLimits.Lifts.poly_descent_rate

-- Geometry/PowerPadding.lean
#print axioms TensorLimits.Lifts.power_subarray
#print axioms TensorLimits.Lifts.embedded_rate
#print axioms TensorLimits.Lifts.recover
#print axioms TensorLimits.Lifts.extend_lift
#print axioms TensorLimits.Lifts.axis_card
#print axioms TensorLimits.Lifts.select_side
#print axioms TensorLimits.Lifts.between_sides
#print axioms TensorLimits.Lifts.binary_power
#print axioms TensorLimits.Lifts.binary_extend
#print axioms TensorLimits.Lifts.padded_witness
#print axioms TensorLimits.Lifts.padded_border_witness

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

-- Geometry/Projection.lean
#print axioms TensorLimits.Projection.primal_dual
#print axioms TensorLimits.Projection.dual_primal
#print axioms TensorLimits.Projection.pairing
#print axioms TensorLimits.Projection.slice_eval
#print axioms TensorLimits.Projection.slice_separates
#print axioms TensorLimits.Projection.change_pairing
#print axioms TensorLimits.Projection.pure_apply
#print axioms TensorLimits.Projection.supported_top
#print axioms TensorLimits.Projection.allZero_kernel
#print axioms TensorLimits.Projection.deletion_kernel
#print axioms TensorLimits.Projection.tests_separate
#print axioms TensorLimits.Projection.axes_iff
#print axioms TensorLimits.Projection.gl_count
#print axioms TensorLimits.Projection.ordered_count
#print axioms TensorLimits.Projection.joint_bound
#print axioms TensorLimits.Projection.lemma_5_3
#print axioms TensorLimits.Projection.read_injective
#print axioms TensorLimits.Projection.primal_pair
#print axioms TensorLimits.Projection.read_pure
#print axioms TensorLimits.Projection.read_reconstruct
#print axioms TensorLimits.Projection.bad_iff_missing
#print axioms TensorLimits.Projection.average_count
#print axioms TensorLimits.Projection.read_pack
#print axioms TensorLimits.Projection.mixed_table
#print axioms TensorLimits.Projection.sampling_bound
#print axioms TensorLimits.Projection.with_complement
#print axioms TensorLimits.Projection.row_mem
#print axioms TensorLimits.Projection.functional_mem
#print axioms TensorLimits.Projection.selected_span
#print axioms TensorLimits.Projection.intersection_rank
#print axioms TensorLimits.Projection.corner_unique
#print axioms TensorLimits.Projection.surviving_rank
#print axioms TensorLimits.Projection.pivot_and_loss
#print axioms TensorLimits.Projection.simultaneous
#print axioms TensorLimits.Projection.two_sets
#print axioms TensorLimits.Projection.prefix_quarter
#print axioms TensorLimits.Projection.deletion_allowance
#print axioms TensorLimits.Projection.retained_count
#print axioms TensorLimits.Projection.stage

-- Geometry/Rates.lean
#print axioms TensorLimits.Lifts.CP.pullback
#print axioms TensorLimits.Lifts.power_add
#print axioms TensorLimits.Lifts.power_mul
#print axioms TensorLimits.Lifts.cost_le
#print axioms TensorLimits.Lifts.cost_rate
#print axioms TensorLimits.Lifts.axis_fintype
#print axioms TensorLimits.Lifts.below_pow

-- Geometry/RefinedFaces.lean
#print axioms TensorLimits.GraphCount.minima_count
#print axioms TensorLimits.GraphCount.low_count

-- Geometry/Selection.lean
#print axioms TensorLimits.Selection.line_bump_absent
#print axioms TensorLimits.Selection.line_bump_present
#print axioms TensorLimits.Selection.coeff_bump
#print axioms TensorLimits.Selection.low_deriv
#print axioms TensorLimits.Selection.mass_deriv
#print axioms TensorLimits.Selection.project_short
#print axioms TensorLimits.Selection.eval_bound
#print axioms TensorLimits.Selection.eval_small
#print axioms TensorLimits.Selection.eval_large
#print axioms TensorLimits.Selection.short_excludes
#print axioms TensorLimits.Selection.digit_delta
#print axioms TensorLimits.Selection.row_difference
#print axioms TensorLimits.Selection.short_kernel
#print axioms TensorLimits.Selection.column_count
#print axioms TensorLimits.Selection.column_bound
#print axioms TensorLimits.Selection.indicator_bound
#print axioms TensorLimits.Selection.indicator_line
#print axioms TensorLimits.Selection.indicator_delta
#print axioms TensorLimits.Selection.polynomial_hom
#print axioms TensorLimits.Selection.polynomial_sf
#print axioms TensorLimits.Selection.polynomial_mass
#print axioms TensorLimits.Selection.polynomial_coeff
#print axioms TensorLimits.Selection.polynomial_eval
#print axioms TensorLimits.Selection.selected_avoids
#print axioms TensorLimits.Selection.select
#print axioms TensorLimits.Selection.coefficient_up
#print axioms TensorLimits.Selection.coefficient_low
#print axioms TensorLimits.Selection.coeff_scale_form
#print axioms TensorLimits.Selection.coeff_append
#print axioms TensorLimits.Selection.D_coeff
#print axioms TensorLimits.Selection.D_sf
#print axioms TensorLimits.Selection.D_low
#print axioms TensorLimits.Selection.D_self
#print axioms TensorLimits.Selection.lowDegree_add
#print axioms TensorLimits.Selection.line_reverse
#print axioms TensorLimits.Selection.coeff_reverse
#print axioms TensorLimits.Selection.line_zero_prod
#print axioms TensorLimits.Selection.partial_empty
#print axioms TensorLimits.Selection.weight_erase
#print axioms TensorLimits.Selection.partial_deriv
#print axioms TensorLimits.Selection.vanish_from_rows
#print axioms TensorLimits.Selection.degree_from_rows
#print axioms TensorLimits.Selection.polynomial_partial
#print axioms TensorLimits.Selection.grouped_product
#print axioms TensorLimits.Selection.residual_size
#print axioms TensorLimits.Selection.matrix_small
#print axioms TensorLimits.Selection.matrix_identity
#print axioms TensorLimits.Selection.matrix_specified
#print axioms TensorLimits.Selection.atoms_specified
#print axioms TensorLimits.Selection.line_agree
#print axioms TensorLimits.Selection.coeff_agree
#print axioms TensorLimits.Selection.atoms_cleared
#print axioms TensorLimits.Selection.score_bound
#print axioms TensorLimits.Selection.score_identity
#print axioms TensorLimits.Selection.hist_bound
#print axioms TensorLimits.Selection.profile_bound
#print axioms TensorLimits.Selection.choose_bound
#print axioms TensorLimits.Selection.row_count
#print axioms TensorLimits.Selection.matrix_volume
#print axioms TensorLimits.Selection.cubic_pattern
#print axioms TensorLimits.Selection.cube_size
#print axioms TensorLimits.Selection.sharpen
#print axioms TensorLimits.Selection.quadratic_lower
#print axioms TensorLimits.Selection.candidates_nonempty
#print axioms TensorLimits.Selection.candidates_avoid
#print axioms TensorLimits.Selection.first_valid
#print axioms TensorLimits.Selection.chosen_avoids
#print axioms TensorLimits.Selection.table_avoids
#print axioms TensorLimits.Selection.table_lower
#print axioms TensorLimits.Selection.clear_table
#print axioms TensorLimits.Selection.clear_output
#print axioms TensorLimits.Selection.rational_to_grid
#print axioms TensorLimits.Selection.rational_quadratic_lower
#print axioms TensorLimits.Selection.combined_volume
#print axioms TensorLimits.Selection.combined_avoids
#print axioms TensorLimits.Selection.simultaneous_avoids
#print axioms TensorLimits.Selection.simultaneous_lower
#print axioms TensorLimits.Selection.address_count
#print axioms TensorLimits.Selection.side_size
#print axioms TensorLimits.Selection.cube_divisible
#print axioms TensorLimits.Selection.all_bit_orders
#print axioms TensorLimits.Selection.all_bit_orders_coupled
#print axioms TensorLimits.Selection.pack_injective
#print axioms TensorLimits.Selection.blocks_injective
#print axioms TensorLimits.Selection.hardSupport_size
#print axioms TensorLimits.Selection.hard_coupled
#print axioms TensorLimits.Selection.hard_independent
#print axioms TensorLimits.Selection.fibre_at
#print axioms TensorLimits.Selection.universal_upper
#print axioms TensorLimits.Selection.hard_coupled_window

-- Geometry/Shapes.lean
#print axioms TensorLimits.Shapes.index_lt
#print axioms TensorLimits.Shapes.index_inj
#print axioms TensorLimits.Shapes.odd_coeff
#print axioms TensorLimits.Shapes.class_mono
#print axioms TensorLimits.Shapes.shape_count
#print axioms TensorLimits.Shapes.outputs_bound
#print axioms TensorLimits.Shapes.count

-- Geometry/Simultaneous.lean
#print axioms TensorLimits.Trade.nested
#print axioms TensorLimits.Trade.exceptional_card
#print axioms TensorLimits.Trade.short_price
#print axioms TensorLimits.Trade.exponential_exception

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

-- Geometry/Typical.lean
#print axioms TensorLimits.Shapes.theorem_9_5_lower

-- Geometry/Walsh.lean
#print axioms TensorLimits.Walsh.ip_comm
#print axioms TensorLimits.Walsh.ip_sub
#print axioms TensorLimits.Walsh.ip_scale
#print axioms TensorLimits.Walsh.ip_pos
#print axioms TensorLimits.Walsh.rem_orth
#print axioms TensorLimits.Walsh.split_energy
#print axioms TensorLimits.Walsh.energy
#print axioms TensorLimits.Walsh.isotropic
#print axioms TensorLimits.Walsh.hit_bound
#print axioms TensorLimits.Walsh.flip_flip
#print axioms TensorLimits.Walsh.flip_dot
#print axioms TensorLimits.Walsh.flip_fresh
#print axioms TensorLimits.Walsh.correlation
#print axioms TensorLimits.Walsh.hit
#print axioms TensorLimits.Walsh.deficit_pos
#print axioms TensorLimits.Walsh.grows
#print axioms TensorLimits.Walsh.declines
#print axioms TensorLimits.Walsh.strict_grow
#print axioms TensorLimits.Walsh.rare
#print axioms TensorLimits.Walsh.tag_count
#print axioms TensorLimits.Walsh.terminal_count
#print axioms TensorLimits.Walsh.unpack_range
#print axioms TensorLimits.Walsh.weights_range
#print axioms TensorLimits.Walsh.unpack_dot
#print axioms TensorLimits.Walsh.digit_succ
#print axioms TensorLimits.Walsh.head_digit
#print axioms TensorLimits.Walsh.tail_digit
#print axioms TensorLimits.Walsh.contains
#print axioms TensorLimits.Walsh.contained
#print axioms TensorLimits.Walsh.avoid
#print axioms TensorLimits.Walsh.test_count
#print axioms TensorLimits.Walsh.volume
#print axioms TensorLimits.Walsh.select_weights
#print axioms TensorLimits.Walsh.hereditary_rank

-- Geometry/WeightedEval.lean
#print axioms TensorLimits.GraphCount.change_weight
#print axioms TensorLimits.GraphCount.of_poly
#print axioms TensorLimits.GraphCount.size_bound
#print axioms TensorLimits.GraphCount.weighted_record
#print axioms TensorLimits.GraphCount.one_record

-- Geometry/Weights.lean
#print axioms TensorLimits.Weights.empty
#print axioms TensorLimits.Weights.add
#print axioms TensorLimits.Weights.step
#print axioms TensorLimits.Weights.mem_exps
#print axioms TensorLimits.Weights.weighted_count
#print axioms TensorLimits.Weights.compression
