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

-- Geometry/BlockDecay.lean
#print axioms TensorLimits.Blocks.cp_powers
#print axioms TensorLimits.Blocks.power_saving
#print axioms TensorLimits.Blocks.decay
#print axioms TensorLimits.Blocks.uniform_decay

-- Geometry/BlockDepth.lean
#print axioms TensorLimits.Interpolation.local_ratio
#print axioms TensorLimits.Interpolation.MatLocal.det_local
#print axioms TensorLimits.Interpolation.reward_deep
#print axioms TensorLimits.Interpolation.local_inverse
#print axioms TensorLimits.Interpolation.local_columns
#print axioms TensorLimits.Interpolation.extract_block

-- Geometry/BlockDepthFull.lean
#print axioms TensorLimits.Interpolation.rank_witness
#print axioms TensorLimits.Interpolation.rank_minor
#print axioms TensorLimits.Interpolation.Binary.isLocal
#print axioms TensorLimits.Interpolation.det_bound
#print axioms TensorLimits.Interpolation.binary_shallow
#print axioms TensorLimits.Interpolation.pick_mul
#print axioms TensorLimits.Interpolation.mul_pick
#print axioms TensorLimits.Interpolation.MatLocal.transp
#print axioms TensorLimits.Interpolation.binary_block
#print axioms TensorLimits.Interpolation.MatLocal.minus
#print axioms TensorLimits.Interpolation.MatLocal.powScale
#print axioms TensorLimits.Interpolation.local_identity
#print axioms TensorLimits.Interpolation.pick_id
#print axioms TensorLimits.Interpolation.complement_pick
#print axioms TensorLimits.Interpolation.extract_projection
#print axioms TensorLimits.Interpolation.local_drawBlock
#print axioms TensorLimits.Interpolation.BlockImage.isLocal
#print axioms TensorLimits.Interpolation.BlockImage.scale
#print axioms TensorLimits.Interpolation.Solves.mono
#print axioms TensorLimits.Interpolation.Solves.step
#print axioms TensorLimits.Interpolation.Supported.left
#print axioms TensorLimits.Interpolation.cost_step
#print axioms TensorLimits.Interpolation.cost_mono
#print axioms TensorLimits.Interpolation.decay_step
#print axioms TensorLimits.Interpolation.decay_bound
#print axioms TensorLimits.Interpolation.projected_as_block
#print axioms TensorLimits.Interpolation.simultaneous_step
#print axioms TensorLimits.Interpolation.interpolation_iteration
#print axioms TensorLimits.Interpolation.simultaneous_interpolation
#print axioms TensorLimits.Interpolation.walsh_binary
#print axioms TensorLimits.Interpolation.walsh_hereditary
#print axioms TensorLimits.Interpolation.totalCost_bound
#print axioms TensorLimits.Interpolation.walsh_simultaneous

-- Geometry/BlockDyadic.lean
#print axioms TensorLimits.Blocks.volume_from_zero
#print axioms TensorLimits.Blocks.dyadic_zero
#print axioms TensorLimits.Controlled.layout_order
#print axioms TensorLimits.Controlled.layout_slot
#print axioms TensorLimits.Controlled.any_prefix
#print axioms TensorLimits.Controlled.exhaustive_full
#print axioms TensorLimits.Controlled.exhaustive_binary
#print axioms TensorLimits.Controlled.exhaustive_rank
#print axioms TensorLimits.Controlled.exhaustive_upper
#print axioms TensorLimits.Controlled.controlled_subquadratic
#print axioms TensorLimits.Controlled.exhaustive_window
#print axioms TensorLimits.Blocks.theorem_2_2_exact

-- Geometry/BlockFunctional.lean
#print axioms TensorLimits.Blocks.simultaneous_functional
#print axioms TensorLimits.Blocks.functional_pivot

-- Geometry/BlockSlice.lean
#print axioms TensorLimits.Blocks.cp_index
#print axioms TensorLimits.Blocks.missing_line

-- Geometry/BlockStrict.lean
#print axioms TensorLimits.Blocks.project_rows
#print axioms TensorLimits.Blocks.strict_rank

-- Geometry/BlockTheorem.lean
#print axioms TensorLimits.Blocks.uniform_strict
#print axioms TensorLimits.Blocks.theorem_2_2
#print axioms TensorLimits.Blocks.dyadic_direct
#print axioms TensorLimits.Blocks.strict_escape
#print axioms TensorLimits.Blocks.dyadic_cost_direct
#print axioms TensorLimits.Blocks.theorem_2_2_witness
#print axioms TensorLimits.Persistence.dyadic_test_only

-- Geometry/BooleanBuild.lean
#print axioms TensorLimits.BooleanPrediction.Bank.Grows.refl
#print axioms TensorLimits.BooleanPrediction.Bank.Grows.trans
#print axioms TensorLimits.BooleanPrediction.Bank.Ready.extend
#print axioms TensorLimits.BooleanPrediction.Bank.constant
#print axioms TensorLimits.BooleanPrediction.Bank.input
#print axioms TensorLimits.BooleanPrediction.Bank.output
#print axioms TensorLimits.BooleanPrediction.Bank.gate
#print axioms TensorLimits.BooleanPrediction.Bank.mux

-- Geometry/BooleanLower.lean
#print axioms TensorLimits.BooleanPrediction.step_depends
#print axioms TensorLimits.BooleanPrediction.stable
#print axioms TensorLimits.BooleanPrediction.equations
#print axioms TensorLimits.BooleanPrediction.count_codes
#print axioms TensorLimits.BooleanPrediction.size_count
#print axioms TensorLimits.BooleanPrediction.prediction_count
#print axioms TensorLimits.BooleanPrediction.pred_mem
#print axioms TensorLimits.BooleanPrediction.scale_bound
#print axioms TensorLimits.BooleanPrediction.simultaneous
#print axioms TensorLimits.BooleanPrediction.theorem_8_4_lower
#print axioms TensorLimits.BooleanPrediction.read_rename
#print axioms TensorLimits.BooleanPrediction.eval_rename
#print axioms TensorLimits.BooleanPrediction.renamed_gate
#print axioms TensorLimits.BooleanPrediction.combine_legal
#print axioms TensorLimits.BooleanPrediction.eval_combine
#print axioms TensorLimits.BooleanPrediction.empty_computes
#print axioms TensorLimits.BooleanPrediction.projection
#print axioms TensorLimits.BooleanPrediction.Computes.compl
#print axioms TensorLimits.BooleanPrediction.Computes.union
#print axioms TensorLimits.BooleanPrediction.finite_or
#print axioms TensorLimits.BooleanPrediction.singleton_computes
#print axioms TensorLimits.BooleanPrediction.every_table
#print axioms TensorLimits.BooleanPrediction.leastCost_spec
#print axioms TensorLimits.BooleanPrediction.least_cost_lower
#print axioms TensorLimits.BooleanPrediction.fixed_advantage
#print axioms TensorLimits.BooleanPrediction.joint_lower
#print axioms TensorLimits.BooleanPrediction.exists_joint
#print axioms TensorLimits.BooleanPrediction.integer_test
#print axioms TensorLimits.BooleanPrediction.hits_le
#print axioms TensorLimits.BooleanPrediction.checked_iff
#print axioms TensorLimits.BooleanPrediction.checked_many
#print axioms TensorLimits.BooleanPrediction.checked_exists
#print axioms TensorLimits.BooleanPrediction.words_complete
#print axioms TensorLimits.BooleanPrediction.all_words
#print axioms TensorLimits.BooleanPrediction.search_spec
#print axioms TensorLimits.BooleanPrediction.search_lower

-- Geometry/BooleanMean.lean
#print axioms TensorLimits.Machine.boolean_mean

-- Geometry/BooleanUpper.lean
#print axioms TensorLimits.BooleanPrediction.Bank.select
#print axioms TensorLimits.BooleanPrediction.Bank.library
#print axioms TensorLimits.BooleanPrediction.Bank.suffix_bank
#print axioms TensorLimits.BooleanPrediction.prefix_cost
#print axioms TensorLimits.BooleanPrediction.exact_boolean
#print axioms TensorLimits.BooleanPrediction.exact_least_cost
#print axioms TensorLimits.BooleanPrediction.fixed_advantage_window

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

-- Geometry/BorderSelection.lean
#print axioms TensorLimits.BorderSelection.extend_identity
#print axioms TensorLimits.BorderSelection.map_line
#print axioms TensorLimits.BorderSelection.map_coeff
#print axioms TensorLimits.BorderSelection.int_line
#print axioms TensorLimits.BorderSelection.int_coeff
#print axioms TensorLimits.BorderSelection.continuous_line
#print axioms TensorLimits.BorderSelection.continuous_coeff
#print axioms TensorLimits.BorderSelection.map_cubic
#print axioms TensorLimits.BorderSelection.complex_coeff
#print axioms TensorLimits.BorderSelection.extract_product
#print axioms TensorLimits.BorderSelection.border_specified
#print axioms TensorLimits.BorderSelection.error_bound
#print axioms TensorLimits.BorderSelection.lower
#print axioms TensorLimits.BorderSelection.hard_binary
#print axioms TensorLimits.BorderSelection.hard_at
#print axioms TensorLimits.BorderSelection.hard_border_independent
#print axioms TensorLimits.BorderSelection.hard_border_coupled
#print axioms TensorLimits.BorderSelection.border_upper
#print axioms TensorLimits.BorderSelection.hard_border_window

-- Geometry/BorderSelectionReal.lean
#print axioms TensorLimits.BorderSelection.RealReading.dyadic
#print axioms TensorLimits.BorderSelection.dyadic_logs
#print axioms TensorLimits.BorderSelection.budget_transfer
#print axioms TensorLimits.BorderSelection.hard_border_real

-- Geometry/Cancellation.lean
#print axioms TensorLimits.Products.cell_card
#print axioms TensorLimits.Products.count_bound
#print axioms TensorLimits.Products.cancellation_bound
#print axioms TensorLimits.Products.shattering
#print axioms TensorLimits.Products.prediction

-- Geometry/CapacityWindow.lean
#print axioms TensorLimits.CapacityWindow.width_one
#print axioms TensorLimits.CapacityWindow.bounded_psi
#print axioms TensorLimits.CapacityWindow.corollary_5_2_upper

-- Geometry/CatalogueData.lean
#print axioms TensorLimits.Catalogue.oracle_correct
#print axioms TensorLimits.Catalogue.zero_certified
#print axioms TensorLimits.Catalogue.valid_certified
#print axioms TensorLimits.Catalogue.selected
#print axioms TensorLimits.Catalogue.select_encoded
#print axioms TensorLimits.Catalogue.enumerated

-- Geometry/CatalogueLaw.lean
#print axioms TensorLimits.Catalogue.poly_cost
#print axioms TensorLimits.Catalogue.rank_sum
#print axioms TensorLimits.Catalogue.simplify_cost
#print axioms TensorLimits.Catalogue.test_correct
#print axioms TensorLimits.Catalogue.power_lift
#print axioms TensorLimits.Catalogue.place_lift
#print axioms TensorLimits.Catalogue.rank_block
#print axioms TensorLimits.Catalogue.rank_upper
#print axioms TensorLimits.Catalogue.rank_comparison
#print axioms TensorLimits.Catalogue.uniform_bounds
#print axioms TensorLimits.Catalogue.approximation_family
#print axioms TensorLimits.Catalogue.prescribed_family
#print axioms TensorLimits.Catalogue.gamma_approx
#print axioms TensorLimits.Catalogue.gamma_binary
#print axioms TensorLimits.Catalogue.gamma_contains
#print axioms TensorLimits.Catalogue.gamma_bounds

-- Geometry/CatalogueSlots.lean
#print axioms TensorLimits.Catalogue.fits
#print axioms TensorLimits.Catalogue.room
#print axioms TensorLimits.Catalogue.disjoint
#print axioms TensorLimits.Catalogue.place_unpacked
#print axioms TensorLimits.Catalogue.inside_place
#print axioms TensorLimits.Catalogue.inside_iff
#print axioms TensorLimits.Catalogue.unique_slot
#print axioms TensorLimits.Catalogue.block_recovers
#print axioms TensorLimits.Catalogue.block_extension
#print axioms TensorLimits.Catalogue.base_cert
#print axioms TensorLimits.Catalogue.block_off
#print axioms TensorLimits.Catalogue.family_inside
#print axioms TensorLimits.Catalogue.family_binary
#print axioms TensorLimits.Catalogue.family_recovers
#print axioms TensorLimits.Catalogue.contains

-- Geometry/CatalogueWindow.lean
#print axioms TensorLimits.Catalogue.lg_ge_one
#print axioms TensorLimits.Catalogue.Window.le
#print axioms TensorLimits.Catalogue.lg_large
#print axioms TensorLimits.Catalogue.excess
#print axioms TensorLimits.Catalogue.absorb

-- Geometry/CertifiedFamily.lean
#print axioms TensorLimits.Lifts.absorb_loss
#print axioms TensorLimits.Lifts.certified_lower
#print axioms TensorLimits.Lifts.certified_coupled

-- Geometry/ChainBase.lean

-- Geometry/ChainBounds.lean
#print axioms TensorLimits.WalshDecode.chain_bounds

-- Geometry/ChainCost.lean
#print axioms TensorLimits.WalshDecode.SharedCost.scalar
#print axioms TensorLimits.WalshDecode.Available.weaken
#print axioms TensorLimits.WalshDecode.Cost.extend
#print axioms TensorLimits.WalshDecode.Cost.shared
#print axioms TensorLimits.WalshDecode.Available.free
#print axioms TensorLimits.WalshDecode.inject_free
#print axioms TensorLimits.WalshDecode.tower_program
#print axioms TensorLimits.WalshDecode.sum_program
#print axioms TensorLimits.WalshDecode.chain_factored
#print axioms TensorLimits.WalshDecode.chain_cost
#print axioms TensorLimits.WalshDecode.shared_real_reading

-- Geometry/ChainCount.lean
#print axioms TensorLimits.WalshDecode.cTree_pos
#print axioms TensorLimits.WalshDecode.cTree_bound

-- Geometry/ChainDual.lean
#print axioms TensorLimits.WalshDecode.dual_special
#print axioms TensorLimits.WalshDecode.dual_square
#print axioms TensorLimits.WalshDecode.dual_inject
#print axioms TensorLimits.WalshDecode.tower_dual

-- Geometry/ChainGrouped.lean
#print axioms TensorLimits.WalshDecode.cGroup_integer

-- Geometry/ChainLead.lean
#print axioms TensorLimits.WalshDecode.cBlock_transform
#print axioms TensorLimits.WalshDecode.cScale_inverse
#print axioms TensorLimits.WalshDecode.cLeading_rational
#print axioms TensorLimits.WalshDecode.cLeading_integer
#print axioms TensorLimits.WalshDecode.extend_col

-- Geometry/ChainPeel.lean
#print axioms TensorLimits.WalshDecode.Peel.zero
#print axioms TensorLimits.WalshDecode.Peel.add
#print axioms TensorLimits.WalshDecode.Peel.sum
#print axioms TensorLimits.WalshDecode.Peel.mul
#print axioms TensorLimits.WalshDecode.Peel.discard
#print axioms TensorLimits.WalshDecode.Peel.extract
#print axioms TensorLimits.WalshDecode.injectE_diff
#print axioms TensorLimits.WalshDecode.injectE_single
#print axioms TensorLimits.WalshDecode.injectE_other

-- Geometry/ChainReading.lean
#print axioms TensorLimits.WalshDecode.chain_table

-- Geometry/ChainRows.lean
#print axioms TensorLimits.WalshDecode.cGroup_mod
#print axioms TensorLimits.WalshDecode.cGroup_div
#print axioms TensorLimits.WalshDecode.cGroup_lt
#print axioms TensorLimits.WalshDecode.grade_Utag
#print axioms TensorLimits.WalshDecode.cGroup_grade
#print axioms TensorLimits.WalshDecode.chain_rows

-- Geometry/ChainScore.lean
#print axioms TensorLimits.WalshDecode.cScore_zero
#print axioms TensorLimits.WalshDecode.cScore_base
#print axioms TensorLimits.WalshDecode.cScore_dual
#print axioms TensorLimits.WalshDecode.cScore_full
#print axioms TensorLimits.WalshDecode.cLog_limits
#print axioms TensorLimits.WalshDecode.cScore_step
#print axioms TensorLimits.WalshDecode.cScore_le
#print axioms TensorLimits.WalshDecode.chain_step

-- Geometry/ChainSelect.lean
#print axioms TensorLimits.WalshDecode.paired_eq
#print axioms TensorLimits.WalshDecode.rowCount_bounds
#print axioms TensorLimits.WalshDecode.pick_eq
#print axioms TensorLimits.WalshDecode.choose_lead
#print axioms TensorLimits.WalshDecode.select_rows

-- Geometry/ChainSplit.lean
#print axioms TensorLimits.WalshDecode.diff_product
#print axioms TensorLimits.WalshDecode.split_clean
#print axioms TensorLimits.WalshDecode.split_dirty

-- Geometry/ChainSystem.lean
#print axioms TensorLimits.WalshDecode.chain_discount
#print axioms TensorLimits.WalshDecode.chainSystem_congruent
#print axioms TensorLimits.WalshDecode.chainSystem_coeff
#print axioms TensorLimits.WalshDecode.chainSystem_coeff'

-- Geometry/ChainTerm.lean

-- Geometry/ChainTheorem.lean
#print axioms TensorLimits.WalshDecode.SharedCost.enlarge
#print axioms TensorLimits.WalshDecode.SharedReading.enlarge
#print axioms TensorLimits.WalshDecode.chain_uniform
#print axioms TensorLimits.WalshDecode.theorem_12_4

-- Geometry/ChainTrivial.lean
#print axioms TensorLimits.WalshDecode.tower_empty
#print axioms TensorLimits.WalshDecode.tower_trivial
#print axioms TensorLimits.WalshDecode.tower_base

-- Geometry/Characteristics.lean
#print axioms TensorLimits.Mixed.locus_count
#print axioms TensorLimits.Mixed.lemma_6_2

-- Geometry/Charge.lean
#print axioms TensorLimits.Charge.bits_bound
#print axioms TensorLimits.Charge.codes

-- Geometry/CommonTables.lean
#print axioms TensorLimits.CommonTables.tail
#print axioms TensorLimits.CommonTables.almost_all
#print axioms TensorLimits.CommonTables.exists_common
#print axioms TensorLimits.CommonTables.common_family
#print axioms TensorLimits.CommonTables.Hard.exact

-- Geometry/CompleteScale.lean
#print axioms TensorLimits.Prediction.quad_le_exp
#print axioms TensorLimits.Prediction.exact_cost
#print axioms TensorLimits.Prediction.equation_10_1_lower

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

-- Geometry/ControlledCost.lean
#print axioms TensorLimits.Controlled.clear_budget
#print axioms TensorLimits.Controlled.cost_law
#print axioms TensorLimits.Controlled.error_law

-- Geometry/ControlledLaw.lean
#print axioms TensorLimits.Controlled.subexp
#print axioms TensorLimits.Controlled.cap_bound
#print axioms TensorLimits.Controlled.finite_real
#print axioms TensorLimits.Controlled.finite_slack
#print axioms TensorLimits.Controlled.rank_law
#print axioms TensorLimits.Controlled.lower_general
#print axioms TensorLimits.Controlled.theorem_2_4

-- Geometry/ControlledSlots.lean
#print axioms TensorLimits.Controlled.eval_sum
#print axioms TensorLimits.Controlled.eval
#print axioms TensorLimits.Controlled.outside
#print axioms TensorLimits.Controlled.one_slot
#print axioms TensorLimits.Controlled.binary_power
#print axioms TensorLimits.Controlled.binary_piece
#print axioms TensorLimits.Controlled.binary_array
#print axioms TensorLimits.Controlled.embed_inside
#print axioms TensorLimits.Controlled.extended
#print axioms TensorLimits.Controlled.placed
#print axioms TensorLimits.Controlled.full
#print axioms TensorLimits.Controlled.binary
#print axioms TensorLimits.Controlled.full_slots
#print axioms TensorLimits.Controlled.finite_bound

-- Geometry/ControlledTest.lean
#print axioms TensorLimits.Controlled.valid
#print axioms TensorLimits.Controlled.complete
#print axioms TensorLimits.Controlled.exponent_eq
#print axioms TensorLimits.Controlled.fits_encoded
#print axioms TensorLimits.Controlled.accept_of_check
#print axioms TensorLimits.Controlled.sound
#print axioms TensorLimits.Controlled.comparison
#print axioms TensorLimits.Controlled.eventual
#print axioms TensorLimits.Controlled.ready
#print axioms TensorLimits.Controlled.stage_le
#print axioms TensorLimits.Controlled.stage_large

-- Geometry/ControlledWork.lean
#print axioms TensorLimits.Controlled.first_field
#print axioms TensorLimits.Controlled.side_bound
#print axioms TensorLimits.Controlled.decoded_sizes
#print axioms TensorLimits.Controlled.terms_bound
#print axioms TensorLimits.Controlled.sweep_bound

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

-- Geometry/DigitGraph.lean

-- Geometry/DigitGraphBounds.lean
#print axioms TensorLimits.DigitGraph.from_seed
#print axioms TensorLimits.DigitGraph.choose_constants

-- Geometry/DigitGraphCells.lean
#print axioms TensorLimits.DigitGraph.read_selected
#print axioms TensorLimits.DigitGraph.precision_attained

-- Geometry/DigitGraphFinal.lean
#print axioms TensorLimits.DigitGraph.lower_9_7
#print axioms TensorLimits.DigitGraph.theorem_9_7

-- Geometry/DigitGraphMax.lean
#print axioms TensorLimits.DigitGraph.attained_shatters
#print axioms TensorLimits.DigitGraph.bounded_counts
#print axioms TensorLimits.DigitGraph.shattered_count
#print axioms TensorLimits.DigitGraph.greatest
#print axioms TensorLimits.DigitGraph.attained_maxima

-- Geometry/DigitGraphRows.lean
#print axioms TensorLimits.DigitGraph.filtered_sum
#print axioms TensorLimits.DigitGraph.step_eval
#print axioms TensorLimits.DigitGraph.root_eval
#print axioms TensorLimits.DigitGraph.formal_term
#print axioms TensorLimits.DigitGraph.grid_depth

-- Geometry/DigitGraphUpper.lean
#print axioms TensorLimits.DigitGraph.full_subset
#print axioms TensorLimits.DigitGraph.bit_cost
#print axioms TensorLimits.DigitGraph.shattering_implies_count
#print axioms TensorLimits.DigitGraph.prefix_count
#print axioms TensorLimits.DigitGraph.graph_cap
#print axioms TensorLimits.DigitGraph.complete_cap
#print axioms TensorLimits.DigitGraph.partial_cap

-- Geometry/EffectiveParity.lean
#print axioms TensorLimits.Prediction.parity_succeeds
#print axioms TensorLimits.Prediction.full_hits
#print axioms TensorLimits.Prediction.effective_zero
#print axioms TensorLimits.Prediction.zero_iff
#print axioms TensorLimits.Prediction.integral_endpoint

-- Geometry/Entropy.lean
#print axioms TensorLimits.Entropy.simplex_exp
#print axioms TensorLimits.Entropy.absorb
#print axioms TensorLimits.Entropy.subset_bits
#print axioms TensorLimits.Entropy.word_count
#print axioms TensorLimits.Entropy.log_words

-- Geometry/ErrorMinor.lean
#print axioms TensorLimits.ErrorMinor.expand
#print axioms TensorLimits.ErrorMinor.card_bound
#print axioms TensorLimits.ErrorMinor.clear_mixed
#print axioms TensorLimits.ErrorMinor.clear_det
#print axioms TensorLimits.ErrorMinor.small_det
#print axioms TensorLimits.ErrorMinor.det_zero_pow
#print axioms TensorLimits.ErrorMinor.det_zero

-- Geometry/ErrorMinorCuts.lean
#print axioms TensorLimits.ErrorMinor.lg_pos
#print axioms TensorLimits.ErrorMinor.error_rank_lt
#print axioms TensorLimits.ErrorMinor.error_rank
#print axioms TensorLimits.ErrorMinor.exact_lift
#print axioms TensorLimits.ErrorMinor.Read.small
#print axioms TensorLimits.ErrorMinor.rank_lift
#print axioms TensorLimits.ErrorMinor.cut_rank
#print axioms TensorLimits.ErrorMinor.cut_rank_exact
#print axioms TensorLimits.ErrorMinor.corollary_6_3_cut

-- Geometry/ErrorMinorRank.lean
#print axioms TensorLimits.ErrorMinor.expand_product
#print axioms TensorLimits.ErrorMinor.submatrix_rank
#print axioms TensorLimits.ErrorMinor.rank_add
#print axioms TensorLimits.ErrorMinor.full_rowRank
#print axioms TensorLimits.ErrorMinor.span_witness
#print axioms TensorLimits.ErrorMinor.rank_minor
#print axioms TensorLimits.ErrorMinor.reduction

-- Geometry/ErrorMinorTensor.lean
#print axioms TensorLimits.ErrorMinor.factor_rank
#print axioms TensorLimits.ErrorMinor.product_cut
#print axioms TensorLimits.ErrorMinor.border_cut
#print axioms TensorLimits.ErrorMinor.corollary_6_3_all_cuts
#print axioms TensorLimits.ErrorMinor.corollary_6_3_exact_cuts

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

-- Geometry/FibreCode.lean
#print axioms TensorLimits.BooleanPrediction.prefix_code
#print axioms TensorLimits.BooleanPrediction.literal_code

-- Geometry/FibreConsequences.lean
#print axioms TensorLimits.BooleanPrediction.SharpBoolean.bound
#print axioms TensorLimits.BooleanPrediction.sharp_time
#print axioms TensorLimits.BooleanPrediction.sharp_mean
#print axioms TensorLimits.BooleanPrediction.common_sharp
#print axioms TensorLimits.BooleanPrediction.common_sharp_exists

-- Geometry/FibreCount.lean
#print axioms TensorLimits.Tails.sparse_half
#print axioms TensorLimits.Tails.sparse_small

-- Geometry/FibreLiteral.lean
#print axioms TensorLimits.BooleanPrediction.literal_level

-- Geometry/FibreMajority.lean
#print axioms TensorLimits.BooleanPrediction.majority_level

-- Geometry/FibreRate.lean
#print axioms TensorLimits.BooleanPrediction.fibre_rate
#print axioms TensorLimits.BooleanPrediction.fibre_range

-- Geometry/FibreScale.lean
#print axioms TensorLimits.BooleanPrediction.fibre_scale

-- Geometry/FibreScore.lean
#print axioms TensorLimits.BooleanPrediction.score_global
#print axioms TensorLimits.BooleanPrediction.score_flip
#print axioms TensorLimits.BooleanPrediction.score_orient

-- Geometry/FibreSearch.lean
#print axioms TensorLimits.BooleanPrediction.fibre_checked_iff
#print axioms TensorLimits.BooleanPrediction.fibre_search_spec

-- Geometry/FibreSelected.lean
#print axioms TensorLimits.BooleanPrediction.fibre_selected

-- Geometry/FibreTheorem.lean
#print axioms TensorLimits.BooleanPrediction.fibre_upper
#print axioms TensorLimits.BooleanPrediction.SharpBoolean.window
#print axioms TensorLimits.BooleanPrediction.theorem_8_4_random

-- Geometry/FibreUniform.lean
#print axioms TensorLimits.BooleanPrediction.all_literal
#print axioms TensorLimits.BooleanPrediction.all_majority
#print axioms TensorLimits.BooleanPrediction.all_fibres

-- Geometry/FibreUnion.lean
#print axioms TensorLimits.BooleanPrediction.finite_union_scaled
#print axioms TensorLimits.BooleanPrediction.finite_union_geometric

-- Geometry/FibreVote.lean
#print axioms TensorLimits.Tails.score_moments
#print axioms TensorLimits.Tails.many_majorities_strong
#print axioms TensorLimits.Tails.many_majorities

-- Geometry/FibreWork.lean
#print axioms TensorLimits.BooleanPrediction.literal_head
#print axioms TensorLimits.BooleanPrediction.majority_head
#print axioms TensorLimits.BooleanPrediction.lower_work
#print axioms TensorLimits.BooleanPrediction.literal_work
#print axioms TensorLimits.BooleanPrediction.majority_work
#print axioms TensorLimits.BooleanPrediction.fibre_work
#print axioms TensorLimits.BooleanPrediction.measured_spec
#print axioms TensorLimits.BooleanPrediction.measured_hits
#print axioms TensorLimits.BooleanPrediction.selector_evaluations
#print axioms TensorLimits.BooleanPrediction.words_length
#print axioms TensorLimits.BooleanPrediction.candidate_count
#print axioms TensorLimits.BooleanPrediction.tested_size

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

-- Geometry/Hadamard.lean
#print axioms TensorLimits.LocalSelection.hadamard_rows
#print axioms TensorLimits.LocalSelection.hadamard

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

-- Geometry/JointLower.lean
#print axioms TensorLimits.Prediction.scale_of_weight
#print axioms TensorLimits.Prediction.lift_success
#print axioms TensorLimits.Prediction.theorem_10_1_lower

-- Geometry/JointScale.lean
#print axioms TensorLimits.Prediction.lg_mono
#print axioms TensorLimits.Prediction.lg_two
#print axioms TensorLimits.Prediction.lg_dyadic
#print axioms TensorLimits.Prediction.log_le
#print axioms TensorLimits.Prediction.size_log
#print axioms TensorLimits.Prediction.cheap_log
#print axioms TensorLimits.Prediction.lower_L
#print axioms TensorLimits.Prediction.lower_J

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

-- Geometry/LocalBound.lean
#print axioms TensorLimits.LocalSelection.log_budget
#print axioms TensorLimits.LocalSelection.lemma_8_3_selection

-- Geometry/LocalRows.lean
#print axioms TensorLimits.LocalSelection.extend_row
#print axioms TensorLimits.LocalSelection.all_rows

-- Geometry/LocalSelection.lean
#print axioms TensorLimits.LocalSelection.mem_bases
#print axioms TensorLimits.LocalSelection.anti
#print axioms TensorLimits.LocalSelection.stable
#print axioms TensorLimits.LocalSelection.choose_unit
#print axioms TensorLimits.LocalSelection.replacement
#print axioms TensorLimits.LocalSelection.abs_dvd
#print axioms TensorLimits.LocalSelection.simultaneous

-- Geometry/MachineBase.lean

-- Geometry/MachineBlocks.lean
#print axioms TensorLimits.Machine.near_anchor
#print axioms TensorLimits.Machine.mux4
#print axioms TensorLimits.Machine.select_blocks
#print axioms TensorLimits.Machine.shrink
#print axioms TensorLimits.Machine.expand

-- Geometry/MachineBoolean.lean
#print axioms TensorLimits.Machine.material.step
#print axioms TensorLimits.Machine.Adds.bank
#print axioms TensorLimits.Machine.source_bank
#print axioms TensorLimits.Machine.hits_correct
#print axioms TensorLimits.Machine.boolean_cost
#print axioms TensorLimits.Machine.boolean_time

-- Geometry/MachineCircuits.lean
#print axioms TensorLimits.Machine.Adds.sub
#print axioms TensorLimits.Machine.Arith.subset
#print axioms TensorLimits.Machine.Adds.extend
#print axioms TensorLimits.Machine.batch
#print axioms TensorLimits.Machine.combine
#print axioms TensorLimits.Machine.table
#print axioms TensorLimits.Machine.gather
#print axioms TensorLimits.Machine.Adds.arith

-- Geometry/MachineExpected.lean
#print axioms TensorLimits.Machine.truncated_forecast
#print axioms TensorLimits.Machine.average_forecast

-- Geometry/MachineLeaf.lean
#print axioms TensorLimits.Machine.leaf

-- Geometry/MachineObstruction.lean
#print axioms TensorLimits.Machine.machine_predicts
#print axioms TensorLimits.Machine.proposition_8_1
#print axioms TensorLimits.Machine.worst_time
#print axioms TensorLimits.Machine.superpolynomial
#print axioms TensorLimits.Machine.removes_padding
#print axioms TensorLimits.Machine.expected_time

-- Geometry/MachinePrediction.lean
#print axioms TensorLimits.Machine.sources_cost
#print axioms TensorLimits.Machine.initial_symbols
#print axioms TensorLimits.Machine.choose_tape
#print axioms TensorLimits.Machine.exact_feasible
#print axioms TensorLimits.Machine.prediction_of_simulation
#print axioms TensorLimits.Machine.prediction_time
#print axioms TensorLimits.Machine.no_polynomial

-- Geometry/MachineRecursion.lean
#print axioms TensorLimits.Machine.Window.weaken
#print axioms TensorLimits.Machine.half
#print axioms TensorLimits.Machine.double
#print axioms TensorLimits.Machine.dyadic

-- Geometry/MachineSimulation.lean
#print axioms TensorLimits.Machine.initial_window
#print axioms TensorLimits.Machine.cost_bound
#print axioms TensorLimits.Machine.simulation

-- Geometry/MachineTime.lean
#print axioms TensorLimits.Machine.half_scale
#print axioms TensorLimits.Machine.time_bound
#print axioms TensorLimits.Machine.power_dominates
#print axioms TensorLimits.Machine.excludes_polynomial

-- Geometry/MachineWindow.lean
#print axioms TensorLimits.Machine.const_mem
#print axioms TensorLimits.Machine.run_add
#print axioms TensorLimits.Machine.drift
#print axioms TensorLimits.Machine.quiet
#print axioms TensorLimits.Machine.off_range
#print axioms TensorLimits.Machine.sector_spec
#print axioms TensorLimits.Machine.block_fin
#print axioms TensorLimits.Machine.build_window

-- Geometry/MaskBinary.lean
#print axioms TensorLimits.MaskBinary.pack_succ
#print axioms TensorLimits.MaskBinary.pack_linear
#print axioms TensorLimits.MaskBinary.radix
#print axioms TensorLimits.MaskBinary.small
#print axioms TensorLimits.MaskBinary.bits
#print axioms TensorLimits.MaskBinary.binary
#print axioms TensorLimits.MaskBinary.pack_bound
#print axioms TensorLimits.MaskBinary.geom_binary
#print axioms TensorLimits.MaskBinary.geom_w
#print axioms TensorLimits.MaskBinary.error
#print axioms TensorLimits.MaskBinary.inject

-- Geometry/MaskCRT.lean
#print axioms TensorLimits.MaskCRT.count

-- Geometry/MaskClear.lean
#print axioms TensorLimits.ErrorMinor.denominator_det

-- Geometry/MaskCode.lean
#print axioms TensorLimits.MaskCode.prime_count
#print axioms TensorLimits.MaskCode.local_width
#print axioms TensorLimits.MaskCode.encode

-- Geometry/MaskColumns.lean
#print axioms TensorLimits.MaskColumns.single
#print axioms TensorLimits.MaskColumns.array

-- Geometry/MaskDenominator.lean
#print axioms TensorLimits.MaskDenominator.clear

-- Geometry/MaskEstimate.lean
#print axioms TensorLimits.MaskColumns.permitted
#print axioms TensorLimits.MaskColumns.modular_columns

-- Geometry/MaskGap.lean
#print axioms TensorLimits.ErrorMinor.large_gap

-- Geometry/MaskGrowth.lean
#print axioms TensorLimits.MaskGrowth.strip

-- Geometry/MaskLengths.lean
#print axioms TensorLimits.MaskLengths.pos
#print axioms TensorLimits.MaskLengths.ternary
#print axioms TensorLimits.MaskLengths.binary
#print axioms TensorLimits.MaskLengths.packed

-- Geometry/MaskPacking.lean
#print axioms TensorLimits.MaskPacking.closed_sum
#print axioms TensorLimits.MaskPacking.ternary_count
#print axioms TensorLimits.MaskPacking.binary_count

-- Geometry/MaskPrime.lean
#print axioms TensorLimits.MaskPrime.integer_cong
#print axioms TensorLimits.MaskPrime.encode

-- Geometry/MaskRational.lean
#print axioms TensorLimits.MaskRational.exact_member
#print axioms TensorLimits.MaskRational.scaled
#print axioms TensorLimits.MaskRational.packing

-- Geometry/MaskReal.lean
#print axioms TensorLimits.ErrorMinor.scale_rows
#print axioms TensorLimits.ErrorMinor.large_cut
#print axioms TensorLimits.ErrorMinor.real_case

-- Geometry/MaskSmall.lean
#print axioms TensorLimits.ErrorMinor.small_det_two
#print axioms TensorLimits.ErrorMinor.small_vanish

-- Geometry/MaskSum.lean
#print axioms TensorLimits.MaskSum.weighted
#print axioms TensorLimits.MaskSum.specialize

-- Geometry/MaskTernary.lean
#print axioms TensorLimits.MaskTernary.inject_eighth
#print axioms TensorLimits.MaskTernary.inject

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

-- Geometry/Prediction.lean
#print axioms TensorLimits.Prediction.wire_count
#print axioms TensorLimits.Prediction.size_le
#print axioms TensorLimits.Prediction.floor_le
#print axioms TensorLimits.Prediction.listed_mono
#print axioms TensorLimits.Prediction.effective
#print axioms TensorLimits.Prediction.listed_junta
#print axioms TensorLimits.Prediction.junta_count
#print axioms TensorLimits.Prediction.listed_count
#print axioms TensorLimits.Prediction.one_shape_count
#print axioms TensorLimits.Prediction.by_size_count
#print axioms TensorLimits.Prediction.prediction_count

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

-- Geometry/RMSCut.lean
#print axioms TensorLimits.ErrorMinor.minor_energy
#print axioms TensorLimits.ErrorMinor.weighted_rank
#print axioms TensorLimits.ErrorMinor.joined_injective
#print axioms TensorLimits.ErrorMinor.flatten_energy
#print axioms TensorLimits.ErrorMinor.theorem_5_1_cuts

-- Geometry/Rates.lean
#print axioms TensorLimits.Lifts.CP.pullback
#print axioms TensorLimits.Lifts.power_add
#print axioms TensorLimits.Lifts.power_mul
#print axioms TensorLimits.Lifts.cost_le
#print axioms TensorLimits.Lifts.cost_rate
#print axioms TensorLimits.Lifts.axis_fintype
#print axioms TensorLimits.Lifts.below_pow

-- Geometry/RatioBits.lean
#print axioms TensorLimits.RatioBits.card_le

-- Geometry/RatioEncoding.lean
#print axioms TensorLimits.RatioEncoding.local_prime
#print axioms TensorLimits.RatioEncoding.encoding
#print axioms TensorLimits.RatioEncoding.split_count

-- Geometry/RatioFamily.lean
#print axioms TensorLimits.RatioFamily.separate

-- Geometry/RatioMinor.lean
#print axioms TensorLimits.RatioMinor.poly_eval
#print axioms TensorLimits.RatioMinor.poly_degree
#print axioms TensorLimits.RatioMinor.index_card

-- Geometry/RatioModules.lean
#print axioms TensorLimits.RatioModules.within_pattern
#print axioms TensorLimits.RatioModules.count
#print axioms TensorLimits.RatioModules.lemma_7_2

-- Geometry/RatioPivot.lean
#print axioms TensorLimits.RatioPivot.dominating
#print axioms TensorLimits.RatioPivot.size_bound
#print axioms TensorLimits.RatioPivot.select
#print axioms TensorLimits.RatioPivot.extend_row
#print axioms TensorLimits.RatioPivot.border_zero
#print axioms TensorLimits.RatioPivot.coeff_eq
#print axioms TensorLimits.RatioPivot.expand
#print axioms TensorLimits.RatioPivot.free
#print axioms TensorLimits.RatioPivot.linear_univ
#print axioms TensorLimits.RatioPivot.pivots
#print axioms TensorLimits.RatioPivot.module_eq

-- Geometry/RatioRank.lean
#print axioms TensorLimits.RatioRank.pivot
#print axioms TensorLimits.RatioRank.sum_cong
#print axioms TensorLimits.RatioRank.independent
#print axioms TensorLimits.RatioRank.card_bound

-- Geometry/RatioSupport.lean
#print axioms TensorLimits.RatioSupport.card_le
#print axioms TensorLimits.RatioSupport.support_bound

-- Geometry/RatioTest.lean
#print axioms TensorLimits.RatioTest.separate

-- Geometry/RealCharge.lean
#print axioms TensorLimits.Products.rounded_le
#print axioms TensorLimits.Products.log_eq
#print axioms TensorLimits.Products.round_charge
#print axioms TensorLimits.Products.parity_subset
#print axioms TensorLimits.Products.corollary_9_4_real
#print axioms TensorLimits.Products.real_hard_label

-- Geometry/RealDigits.lean
#print axioms TensorLimits.RealDigits.to_256
#print axioms TensorLimits.RealDigits.of_ceil
#print axioms TensorLimits.RealDigits.sandwich
#print axioms TensorLimits.RealDigits.transfer_lower
#print axioms TensorLimits.RealDigits.bounded_counts
#print axioms TensorLimits.RealDigits.shattered_count
#print axioms TensorLimits.RealDigits.theorem_9_7
#print axioms TensorLimits.RealDigits.partial_cap
#print axioms TensorLimits.RealDigits.restricted_cap
#print axioms TensorLimits.RealDigits.full_to_partial
#print axioms TensorLimits.RealDigits.partial_bound
#print axioms TensorLimits.RealDigits.theorem_9_7_all

-- Geometry/RealPrediction.lean
#print axioms TensorLimits.RealPrediction.reduce
#print axioms TensorLimits.RealPrediction.parity
#print axioms TensorLimits.RealPrediction.theorem_10_1_lower
#print axioms TensorLimits.RealPrediction.zero_iff
#print axioms TensorLimits.RealPrediction.integral_endpoint

-- Geometry/RefinedFaces.lean
#print axioms TensorLimits.GraphCount.minima_count
#print axioms TensorLimits.GraphCount.low_count

-- Geometry/RegisterCompiler.lean
#print axioms TensorLimits.Registers.operand_lt
#print axioms TensorLimits.Registers.legal
#print axioms TensorLimits.Registers.operate_code
#print axioms TensorLimits.Registers.circuit_operand
#print axioms TensorLimits.Registers.circuit_run
#print axioms TensorLimits.Registers.expanded_unary
#print axioms TensorLimits.Registers.expanded_mul
#print axioms TensorLimits.Registers.formal_operand
#print axioms TensorLimits.Registers.formal_depth
#print axioms TensorLimits.Registers.decode_bijective
#print axioms TensorLimits.Registers.transfer
#print axioms TensorLimits.Shapes.theorem_9_5_upper_shape
#print axioms TensorLimits.Shapes.positive_size
#print axioms TensorLimits.Shapes.theorem_9_5_lower_all
#print axioms TensorLimits.Shapes.theorem_9_5

-- Geometry/RegisterSemantics.lean
#print axioms TensorLimits.Shapes.input_inj
#print axioms TensorLimits.Shapes.param_inj
#print axioms TensorLimits.Shapes.gate_inj
#print axioms TensorLimits.Shapes.param_ne_input
#print axioms TensorLimits.Shapes.param_ne_gate
#print axioms TensorLimits.Shapes.input_ne_gate
#print axioms TensorLimits.Shapes.filterSum
#print axioms TensorLimits.Shapes.univSum
#print axioms TensorLimits.Shapes.step_formula
#print axioms TensorLimits.Shapes.atInput
#print axioms TensorLimits.Shapes.atParam
#print axioms TensorLimits.Shapes.atGate
#print axioms TensorLimits.Shapes.valid_gate
#print axioms TensorLimits.Shapes.valid_operand
#print axioms TensorLimits.Shapes.term_valid

-- Geometry/RowBudget.lean
#print axioms TensorLimits.WalshDecode.row_choice_core
#print axioms TensorLimits.WalshDecode.row_choice
#print axioms TensorLimits.WalshDecode.eventual_hfit
#print axioms TensorLimits.WalshDecode.eventual_row_choice
#print axioms TensorLimits.WalshDecode.row_gates_from_budget

-- Geometry/RowSwitch.lean
#print axioms TensorLimits.WalshDecode.rejoin
#print axioms TensorLimits.WalshDecode.Cost.lift_one
#print axioms TensorLimits.WalshDecode.Cost.lift
#print axioms TensorLimits.WalshDecode.switch_cost
#print axioms TensorLimits.WalshDecode.row_cost

-- Geometry/SeedGraph.lean
#print axioms TensorLimits.SeedGraph.unit_coeff
#print axioms TensorLimits.SeedGraph.unit_local
#print axioms TensorLimits.SeedGraph.scaled_edge
#print axioms TensorLimits.SeedGraph.scaled_mul
#print axioms TensorLimits.SeedGraph.cost_param
#print axioms TensorLimits.SeedGraph.cost_col
#print axioms TensorLimits.SeedGraph.cost_root
#print axioms TensorLimits.SeedGraph.toll_unary
#print axioms TensorLimits.SeedGraph.toll_binary
#print axioms TensorLimits.SeedGraph.scaled_tree
#print axioms TensorLimits.SeedGraph.depth
#print axioms TensorLimits.SeedGraph.step_eq
#print axioms TensorLimits.SeedGraph.param_ne_col
#print axioms TensorLimits.SeedGraph.param_ne_root
#print axioms TensorLimits.SeedGraph.col_ne_root
#print axioms TensorLimits.SeedGraph.param_inj
#print axioms TensorLimits.SeedGraph.col_inj
#print axioms TensorLimits.SeedGraph.param_value
#print axioms TensorLimits.SeedGraph.first_value
#print axioms TensorLimits.SeedGraph.next_value
#print axioms TensorLimits.SeedGraph.root_value
#print axioms TensorLimits.SeedGraph.sum_select
#print axioms TensorLimits.SeedGraph.trace_value
#print axioms TensorLimits.SeedGraph.output_value
#print axioms TensorLimits.SeedGraph.integral

-- Geometry/SeedGraphParity.lean
#print axioms TensorLimits.SeedGraph.corollary_9_6_lower
#print axioms TensorLimits.SeedGraph.bounded_counts
#print axioms TensorLimits.SeedGraph.shattered_count
#print axioms TensorLimits.SeedGraph.corollary_9_6

-- Geometry/SeedGraphRounded.lean
#print axioms TensorLimits.SeedGraph.attained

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

-- Geometry/SignMixture.lean
#print axioms TensorLimits.Tails.tilt_sum
#print axioms TensorLimits.Tails.tilt_mixed
#print axioms TensorLimits.Tails.tilt_covariance
#print axioms TensorLimits.Tails.mixture_variance

-- Geometry/SignTail.lean
#print axioms TensorLimits.Tails.tilt_score
#print axioms TensorLimits.Tails.sign_tail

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

-- Geometry/UniformTail.lean
#print axioms TensorLimits.UniformTail.rare_card
#print axioms TensorLimits.UniformTail.union_from
#print axioms TensorLimits.UniformTail.all_levels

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

-- Geometry/WalshDecode.lean
#print axioms TensorLimits.WalshDecode.mask_inj
#print axioms TensorLimits.WalshDecode.code_bound
#print axioms TensorLimits.WalshDecode.code_digit
#print axioms TensorLimits.WalshDecode.addr_int
#print axioms TensorLimits.WalshDecode.addr_lt
#print axioms TensorLimits.WalshDecode.row_inj
#print axioms TensorLimits.WalshDecode.total_univ
#print axioms TensorLimits.WalshDecode.clear_den
#print axioms TensorLimits.WalshDecode.block_coefficients
#print axioms TensorLimits.WalshDecode.solve_tags

-- Geometry/WalshDecodeCost.lean
#print axioms TensorLimits.WalshDecode.Cost.sum
#print axioms TensorLimits.WalshDecode.Cost.pow
#print axioms TensorLimits.WalshDecode.factored
#print axioms TensorLimits.WalshDecode.plain_free
#print axioms TensorLimits.WalshDecode.channel_free
#print axioms TensorLimits.WalshDecode.linear_free
#print axioms TensorLimits.WalshDecode.expression_cost

-- Geometry/WalshDecodeLead.lean
#print axioms TensorLimits.WalshDecode.wt_le
#print axioms TensorLimits.WalshDecode.adapt_local
#print axioms TensorLimits.WalshDecode.ff_expand
#print axioms TensorLimits.WalshDecode.diagInt_cast
#print axioms TensorLimits.WalshDecode.block_transform
#print axioms TensorLimits.WalshDecode.scale_inverse
#print axioms TensorLimits.WalshDecode.leading_rational
#print axioms TensorLimits.WalshDecode.leading_integer

-- Geometry/WalshDecodePower.lean
#print axioms TensorLimits.WalshDecode.diff_add
#print axioms TensorLimits.WalshDecode.diff_mul
#print axioms TensorLimits.WalshDecode.diff_zero
#print axioms TensorLimits.WalshDecode.diff_sum
#print axioms TensorLimits.WalshDecode.diff_coordinate
#print axioms TensorLimits.WalshDecode.erase_grade
#print axioms TensorLimits.WalshDecode.erase_wt
#print axioms TensorLimits.WalshDecode.erase_mult
#print axioms TensorLimits.WalshDecode.diff_affine
#print axioms TensorLimits.WalshDecode.diff_one
#print axioms TensorLimits.WalshDecode.ff_step
#print axioms TensorLimits.WalshDecode.Stripped.add
#print axioms TensorLimits.WalshDecode.Stripped.mul
#print axioms TensorLimits.WalshDecode.Stripped.sum
#print axioms TensorLimits.WalshDecode.strip_coordinate
#print axioms TensorLimits.WalshDecode.power_rows

-- Geometry/WalshDecodeProduct.lean
#print axioms TensorLimits.WalshDecode.front_cons
#print axioms TensorLimits.WalshDecode.back_cons
#print axioms TensorLimits.WalshDecode.diff_bits
#print axioms TensorLimits.WalshDecode.split_product
#print axioms TensorLimits.WalshDecode.ordinary_rows
#print axioms TensorLimits.WalshDecode.grade_code
#print axioms TensorLimits.WalshDecode.term_rows

-- Geometry/WalshDecodeReading.lean
#print axioms TensorLimits.WalshDecode.transform_linear
#print axioms TensorLimits.WalshDecode.system_expression
#print axioms TensorLimits.WalshDecode.full_table

-- Geometry/WalshDecodeSystem.lean
#print axioms TensorLimits.WalshDecode.system_leading
#print axioms TensorLimits.WalshDecode.system_congruent
#print axioms TensorLimits.WalshDecode.decoder_exists

-- Geometry/WalshFamily.lean
#print axioms TensorLimits.WalshDecode.grid_lift
#print axioms TensorLimits.WalshDecode.row_bound
#print axioms TensorLimits.WalshDecode.row_program

-- Geometry/WalshPrecision.lean
#print axioms TensorLimits.WalshDecode.spacing_gt
#print axioms TensorLimits.WalshDecode.spacing_ge
#print axioms TensorLimits.WalshDecode.grid_size

-- Geometry/WalshTheorem.lean
#print axioms TensorLimits.WalshDecode.first_estimate
#print axioms TensorLimits.WalshDecode.row_total
#print axioms TensorLimits.WalshDecode.small_exact
#print axioms TensorLimits.WalshDecode.exact_at
#print axioms TensorLimits.WalshDecode.all_budgets
#print axioms TensorLimits.WalshDecode.real_reading
#print axioms TensorLimits.WalshDecode.theorem_12_1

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
