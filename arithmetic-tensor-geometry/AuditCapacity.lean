import Capacity.Line
import Capacity.RMS
import Lean.Util.CollectAxioms

open Lean
#print Capacity.jet
#print Capacity.along
#print Capacity.bit
#print Capacity.value
#print Capacity.border
#print Capacity.Reads
#print Capacity.scale
#print Capacity.tensorBorder
#print Capacity.TensorReads
#print Capacity.CanonicalReads
#print Capacity.RMSReads
#print Capacity.PointwiseReads
#print Capacity.DecoupledReads
#check Capacity.lemma_3_1
#check Capacity.shattering_bound
#check Capacity.tensor_tolerance_bound
#check Capacity.tensor_combined_bound
#check Capacity.canonical_shattering_bound
#check Capacity.rms_shattering_bound
#check Capacity.pointwise_shattering_bound
#check Capacity.decoupled_shattering_bound
#print axioms Capacity.jet_modulus
#print axioms Capacity.lemma_3_1
#print axioms Capacity.shattering_bound
#print axioms Capacity.tensor_combined_bound
#print axioms Capacity.canonical_shattering_bound
#print axioms Capacity.rms_shattering_bound
#print axioms Capacity.pointwise_shattering_bound
#print axioms Capacity.decoupled_shattering_bound

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let names : List Name := [
    `Capacity.count_lt,
    `Capacity.card_degree,
    `Capacity.jet_add,
    `Capacity.jet_zero,
    `Capacity.jet_comm,
    `Capacity.jet_add_degree,
    `Capacity.jet_add_self,
    `Capacity.small,
    `Capacity.coeff_along_zero,
    `Capacity.binary_unit,
    `Capacity.lemma_3_1,
    `Capacity.jet_modulus,
    `Capacity.jet_kill,
    `Capacity.jet_drop_add,
    `Capacity.jet_drop,
    `Capacity.jet_drop_sum,
    `Capacity.jet_bound,
    `Capacity.jet_small,
    `Capacity.jet_grid,
    `Capacity.reverse_tail,
    `Capacity.reverse_small,
    `Capacity.log_lower,
    `Capacity.budget_cases,
    `Capacity.jet_neg,
    `Capacity.jet_cont,
    `Capacity.border_drop,
    `Capacity.precision_obstruction,
    `Capacity.modulus_obstruction,
    `Capacity.restrict_border,
    `Capacity.shattering_bound,
    `Capacity.tensor_degree,
    `Capacity.tensor_norm,
    `Capacity.tensor_border_eq,
    `Capacity.tensor_reads_iff,
    `Capacity.tensor_shattering_bound,
    `Capacity.tensor_tolerance_bound,
    `Capacity.tensor_combined_bound,
    `Capacity.short_tensor_bound,
    `Capacity.canonical_shattering_bound,
    `Capacity.rms_pointwise,
    `Capacity.rms_to_canonical,
    `Capacity.rms_shattering_bound,
    `Capacity.pointwise_shattering_bound,
    `Capacity.decoupled_shattering_bound]
  let env ← getEnv
  for nm in names do
    unless env.contains nm do
      throwError "Missing public theorem {nm}"
  let (_, st) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for a in st.axioms do
    unless allowed.contains a do
      throwError "Unexpected axiom dependency {a}"
  logInfo m!"Checked {names.length} public theorems. Their joint axiom dependencies are {st.axioms}."
