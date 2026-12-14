import Capacity.Expand
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clearing denominators after a low-degree translation

The grid hypothesis concerns the whole vector Z. No choice of
representation of Z, and no bounds on individual summands, are needed.
An integral translation by a multiple of w produces a corresponding
divisibility gain for every partial of order strictly below d-s.
-/

namespace Capacity
open Finset

private theorem sum_factors {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℝ) (K : ℝ) (h : ∀ i ∈ S, ∃ z : ℤ, f i = K * z) :
    ∃ z : ℤ, (∑ i ∈ S, f i) = K * z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨z, hz⟩ := h a (mem_insert_self _ _)
    obtain ⟨w, hw⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    exact ⟨z+w, by rw [sum_insert ha, hz, hw, Int.cast_add, mul_add]⟩

private theorem jet_clear {m d b s : ℕ} (c : Finset (Fin m) → ℤ)
    (hc : ∀ A, A.card ≠ d → c A = 0)
    (Z : Fin m → ℝ) (hz : ∀ i, ∃ z : ℤ, (2 : ℝ)^b * Z i = z)
    (J : Finset (Fin m)) (hj : d ≤ J.card+s) :
    ∃ z : ℤ, (2 : ℝ)^(b*s) * jet (fun A => (c A : ℝ)) J Z = z := by
  choose z hz' using hz
  unfold jet
  rw [Finset.mul_sum]
  suffices h : ∃ z' : ℤ, (∑ A ∈ (univ : Finset (Finset (Fin m))).filter (fun A => J ⊆ A),
      (2 : ℝ)^(b*s) * ((c A : ℝ) * ∏ i ∈ A \ J, Z i)) = 1 * z' by
    simpa only [one_mul] using h
  apply sum_factors
  intro A hA
  by_cases h : A.card = d
  · have hsub : J ⊆ A := (mem_filter.mp hA).2
    have hsize : (A \ J).card ≤ s := by rw [card_sdiff_of_subset hsub, h]; omega
    refine ⟨(2 : ℤ)^(b*(s-(A \ J).card)) * c A * ∏ i ∈ A \ J, z i, ?_⟩
    simp only [one_mul, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_ofNat,
      ← hz', prod_mul_distrib, prod_const, ← pow_mul]
    rw [show b*s = b*(s-(A \ J).card) + b*(A \ J).card by
      rw [← Nat.mul_add, Nat.sub_add_cancel hsize], pow_add]
    ring
  · exact ⟨0, by simp [hc A h]⟩

/-- With no jet of order below d-s at Z, the translated jet has a bounded
denominator and gains a factor of w for each missing order. -/
theorem jet_grid {m d b s : ℕ} (c : Finset (Fin m) → ℤ)
    (hc : ∀ A, A.card ≠ d → c A = 0)
    (Z : Fin m → ℝ) (hz : ∀ i, ∃ z : ℤ, (2 : ℝ)^b * Z i = z)
    (hdrop : ∀ J : Finset (Fin m), J.card + s < d → jet (fun A => (c A : ℝ)) J Z = 0)
    (g : Fin m → ℤ) (w : ℕ) (I : Finset (Fin m)) :
    ∃ n : ℤ, (2:ℝ)^(b*s) * jet (fun A => (c A : ℝ)) I
      (Z + fun i => (w:ℝ) * (g i : ℝ)) = (w:ℝ)^(d-I.card-s) * n := by
  rw [jet_add, jet, Finset.mul_sum]
  apply sum_factors
  intro J hJ
  by_cases h : J.card + s < d
  · exact ⟨0, by simp [hdrop J h]⟩
  have hsub : I ⊆ J := (mem_filter.mp hJ).2
  have hsize : d-I.card-s ≤ (J \ I).card := by rw [card_sdiff_of_subset hsub]; omega
  obtain ⟨z, hz'⟩ := jet_clear c hc Z hz J (le_of_not_gt h)
  refine ⟨z * (w : ℤ)^((J \ I).card-(d-I.card-s)) * ∏ i ∈ J \ I, g i, ?_⟩
  rw [← mul_assoc, hz', prod_mul_distrib, prod_const]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_prod]
  conv =>
    lhs
    rw [← Nat.add_sub_of_le hsize, pow_add]
  ring

end Capacity
