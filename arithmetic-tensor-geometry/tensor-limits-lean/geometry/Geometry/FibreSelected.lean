import Geometry.FibreSearch
import Geometry.FibreTheorem

/-! # Deterministic selection of the Boolean window -/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open Finset
open scoped Classical

theorem fibre_selected (n : ℕ) (hn : 128 ≤ n.log2) :
    ∃ T, fibreSearch n = some T ∧ Checked T ∧ SharpBoolean T := by
  have hr := fibre_rate n hn
  rw [Nat.add_mul] at hr
  obtain ⟨A,hA,h₁⟩ := checked_many n
  obtain ⟨B,hB,h₂⟩ := all_fibres n hn
  have hs : (A ∪ B).card < (univ : Finset (Input n → Bool)).card := by
    have hu := Nat.mul_le_mul_right (n.log2+1) (card_union_le A B)
    rw [Nat.add_mul] at hu
    have hh := (Nat.mul_le_mul_left A.card (show n.log2+1 ≤ n+1 by omega)).trans hA
    simp only [card_univ,Fintype.card_fun,Input,Fintype.card_fin,Fintype.card_bool]
    by_contra! h'
    have he := Nat.mul_le_mul h' (show 3 ≤ n.log2+1 by omega)
    have : 0 < 2^(2^n) := by positivity
    omega
  obtain ⟨T,_,ht⟩ := exists_mem_notMem_of_card_lt_card hs
  simp only [mem_union,not_or] at ht
  obtain ⟨hl,hm,_⟩ := h₂ _ ht.2
  obtain ⟨U,hu,hc,hl',hm'⟩ := fibre_search_spec n ⟨T,h₁ _ ht.1,hl,hm⟩
  refine ⟨U,hu,hc,fun η hp he => ⟨?_,fibre_upper hn U hl' hm' η hp he⟩⟩
  have hv : succeeds U (leastCost U η) η := (leastCost_spec U he).1
  exact scale_bound (by omega) hv.1 (by positivity) ((checked_iff U).mp hc _ η hp.le he hv).le

end TensorLimits.BooleanPrediction
