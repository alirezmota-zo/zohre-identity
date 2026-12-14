import Capacity.Expand
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The reverse estimate for an independent large modulus

Expand at the perturbed target. Once the low partials vanish, regroup
the surviving terms by their original monomial. Only subsets of that
monomial can occur, so there are at most 2^d inner terms per monomial.
-/

namespace Capacity
open Finset

private theorem reverse_term {m d : ℕ} (c : Finset (Fin m) → ℤ)
    (x e : Fin m → ℝ) (hm : m = 4*d) (hn : ∀ A, (c A).natAbs ≤ 1)
    (hx : ∀ i, |x i| ≤ 2) (he : ∀ i, |e i| ≤ ((2:ℝ)^8)⁻¹)
    (A I : Finset (Fin m)) (hd : A.card = d) (hI : 3*m < 16*I.card) :
    |(c A : ℝ) * (∏ i ∈ A \ I, x i) * ∏ i ∈ I, e i| ≤
      (2:ℝ)^d * ((2:ℝ)^(m+2*d+1))⁻¹ := by
  have hcoef : |(c A : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hn A
  have hp : |∏ i ∈ A \ I, x i| ≤ (2:ℝ)^d := by
    rw [Finset.abs_prod]
    have hc : (A \ I).card ≤ d := hd ▸ card_le_card sdiff_subset
    refine (prod_le_prod (fun i _ => abs_nonneg (x i)) (fun i _ => hx i)).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) hc
  have hq : |∏ i ∈ I, e i| ≤ ((2:ℝ)^(m+2*d+1))⁻¹ := by
    rw [Finset.abs_prod]
    refine (prod_le_prod (fun i _ => abs_nonneg (e i)) (fun i _ => he i)).trans ?_
    rw [prod_const, inv_pow, ← pow_mul]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [abs_mul, abs_mul]
  have hcp := mul_le_mul hcoef hp (abs_nonneg _) zero_le_one
  rw [one_mul] at hcp
  exact mul_le_mul hcp hq (abs_nonneg _) (by positivity)

/-- If the mixed partials of order at most 3m/16 vanish at a point of the cube of
radius 2, a perturbation by at most 1/256 yields an absolute value below one. -/
theorem reverse_tail {m d : ℕ} (c : Finset (Fin m) → ℤ) (x e : Fin m → ℝ)
    (hm : m = 4*d) (hc : ∀ A, A.card ≠ d → c A = 0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (hx : ∀ i, |x i| ≤ 2)
    (he : ∀ i, |e i| ≤ ((2:ℝ)^8)⁻¹)
    (hzero : ∀ I : Finset (Fin m), 16*I.card ≤ 3*m →
      jet (fun A => (c A : ℝ)) I x = 0) :
    |jet (fun A => (c A : ℝ)) ∅ (x+e)| < 1 := by
  let U := (univ : Finset (Finset (Fin m)))
  let D := U.filter (fun I => 3*m < 16*I.card)
  let T := (2:ℝ)^d * ((2:ℝ)^(m+2*d+1))⁻¹
  let val (A I : Finset (Fin m)) := (c A : ℝ) * (∏ i ∈ A \ I, x i) * ∏ i ∈ I, e i
  have hregroup : jet (fun A => (c A : ℝ)) ∅ (x+e) =
      ∑ A ∈ U, ∑ I ∈ D.filter (fun I => I ⊆ A), val A I := by
    rw [jet_add]
    change (∑ I ∈ U.filter (fun I => ∅ ⊆ I),
      jet (fun A => (c A : ℝ)) I x * ∏ i ∈ I \ ∅, e i) = _
    have hU : U.filter (fun I => ∅ ⊆ I) = U := by ext; simp
    rw [hU]
    simp only [sdiff_empty]
    trans (∑ I ∈ D, jet (fun A => (c A : ℝ)) I x * ∏ i ∈ I, e i)
    · symm
      apply sum_subset (filter_subset _ _)
      intro I hi hout
      have hle : 16*I.card ≤ 3*m := le_of_not_gt fun h => hout (mem_filter.mpr ⟨hi,h⟩)
      rw [hzero I hle, zero_mul]
    · simp only [jet, sum_mul, val]
      apply sum_comm'
      intro I A
      simp only [U, mem_filter, mem_univ, true_and, and_true]
  have hinner (A : Finset (Fin m)) :
      |∑ I ∈ D.filter (fun I => I ⊆ A), val A I| ≤ 2^d * T := by
    by_cases hd : A.card = d
    · let W := D.filter (fun I => I ⊆ A)
      have hw : W.card ≤ 2^d := by
        have hsub : W ⊆ A.powerset := fun _ hi => mem_powerset.mpr (mem_filter.mp hi).2
        simpa only [card_powerset, hd] using card_le_card hsub
      refine (abs_sum_le_sum_abs _ W).trans ?_
      calc
        _ ≤ W.card • T := sum_le_card_nsmul _ _ _ fun I hi =>
          reverse_term c x e hm hn hx he A I hd (mem_filter.mp (mem_filter.mp hi).1).2
        _ ≤ _ := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by unfold T; positivity)
    · simp only [val, hc A hd, Int.cast_zero, zero_mul, sum_const_zero, abs_zero]
      unfold T
      positivity
  have hu : U.card = 2^m := by simp [U]
  rw [hregroup]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ U) ?_
  refine lt_of_le_of_lt (sum_le_card_nsmul _ _ _ fun A _ => hinner A) ?_
  rw [hu, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold T
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, mul_inv_lt_iff₀ (by positivity), one_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

end Capacity
