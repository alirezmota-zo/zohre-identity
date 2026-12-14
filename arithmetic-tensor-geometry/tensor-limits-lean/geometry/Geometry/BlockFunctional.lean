import TensorLimits.Blocks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Simultaneous rational functionals and pivot coordinates -/
namespace TensorLimits.Blocks
open Finset

lemma simultaneous_functional {n : ℕ} (A : Fin n → Fin n → ℚ) (h : ∀ i, ∃ k, A i k ≠ 0) :
    ∃ t : Fin n → ℚ, ∀ i, (∑ k, t k * A i k) ≠ 0 := by
  suffices ∀ s : Finset (Fin n), ∃ t : Fin n → ℚ, ∀ i ∈ s, (∑ k, t k * A i k) ≠ 0 by
    obtain ⟨t,ht⟩ := this univ
    exact ⟨t,fun i => ht i (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨k,hk⟩ := h i
    let bad := fun j => -(∑ l, t l * A j l) / A j k
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (univ.image bad)
    refine ⟨fun l => t l + if l = k then c else 0,fun j hj => ?_⟩
    simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    by_cases hkj : A j k = 0
    · rw [hkj,mul_zero,add_zero]
      exact ht j ((mem_insert.mp hj).resolve_left (by rintro rfl; exact hk hkj))
    · intro hz
      apply hc
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      exact ((eq_div_iff hkj).mpr (eq_neg_of_add_eq_zero_right hz)).symm

lemma functional_pivot {n : ℕ} (t : Fin n → ℚ) (i : Fin n) (ht : t i ≠ 0)
    (v : Fin n → ℚ) (hv : ∑ k, t k * v k = 0) (k : Fin n) :
    (∑ j ∈ Finset.univ.erase i, v j * ((if k = j then 1 else 0) -
      (if k = i then t j / t i else 0))) = v k := by
  by_cases h : k = i
  · subst k
    rw [← add_sum_erase _ _ (mem_univ i)] at hv
    calc
      _ = ∑ j ∈ univ.erase i, -(t j * v j) / t i := by
        apply sum_congr rfl
        intro j hj
        rw [if_neg (Ne.symm (mem_erase.mp hj).1),if_pos rfl]
        ring
      _ = v i := by
        simp only [div_eq_mul_inv,←Finset.sum_mul]
        rw [←div_eq_mul_inv,sum_neg_distrib,div_eq_iff ht,mul_comm (v i)]
        exact (eq_neg_of_add_eq_zero_left hv).symm
  · simp [h,mul_ite]

end TensorLimits.Blocks
