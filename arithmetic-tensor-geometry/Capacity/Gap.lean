import Capacity.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The analytic side of the integrality gap

A degree-d squarefree form with coefficients of absolute value at most one
has a small mixed partial on the cube of radius 1/K. For m = 4d, K ≥ 256
and the stated strict budget, the partial is still smaller than one after
clearing the allowed denominator.
-/

namespace Capacity
open Finset

/-- Bound a mixed partial, including the form itself at the empty set. -/
theorem jet_bound {m d : ℕ} (c : Finset (Fin m) → ℤ) (I : Finset (Fin m))
    (x : Fin m → ℝ) (K : ℝ) (hc : ∀ A, A.card ≠ d → c A = 0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (hx : ∀ i, |x i| ≤ K⁻¹) (hK : 0 < K) :
    |jet (fun A => (c A : ℝ)) I x| ≤ (2 : ℝ)^m * (K⁻¹)^(d-I.card) := by
  let S := (Finset.univ : Finset (Finset (Fin m))).filter (fun A => I ⊆ A)
  have hcard : S.card ≤ 2^m := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using S.card_le_univ
  unfold jet
  refine (abs_sum_le_sum_abs _ S).trans ?_
  calc
    _ ≤ S.card • (K⁻¹)^(d-I.card) := by
      apply Finset.sum_le_card_nsmul
      intro A hA
      by_cases hd : A.card = d
      · have hsub : I ⊆ A := (mem_filter.mp hA).2
        have hcoef : |(c A : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast hn A
        rw [abs_mul, Finset.abs_prod]
        calc
          _ ≤ 1 * ∏ i ∈ A \ I, K⁻¹ :=
            mul_le_mul hcoef (Finset.prod_le_prod (fun i _ => abs_nonneg (x i))
              (fun i _ => hx i)) (Finset.prod_nonneg fun i _ => abs_nonneg (x i)) zero_le_one
          _ = _ := by rw [one_mul, Finset.prod_const, card_sdiff_of_subset hsub, hd]
      · simp only [hc A hd, Int.cast_zero, zero_mul, abs_zero]
        positivity
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- A logarithmic budget bounds the cleared value. The reciprocal tolerance
K is real and is independent of any modulus. -/
theorem jet_small {m d s b : ℕ} (c : Finset (Fin m) → ℤ) (I : Finset (Fin m))
    (x : Fin m → ℝ) (K : ℝ) (hm : m = 4*d) (hc : ∀ A, A.card ≠ d → c A = 0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (hI : I.card ≤ s) (hx : ∀ i, |x i| ≤ K⁻¹)
    (hK : 2^8 ≤ K) (hbudget : 16*(1+(b:ℝ)/(2*(Real.log K / Real.log 2)))*s < m) :
    |(2:ℝ)^(b*s) * jet (fun A => (c A : ℝ)) I x| < 1 := by
  have hK' : 1 < K := lt_of_lt_of_le (by norm_num) hK
  have hpos : 0 < K := zero_lt_one.trans hK'
  have hlK := Real.log_pos hK'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 := Real.log_le_log (by norm_num) hK
  rw [Real.log_pow] at h8
  norm_num at h8
  rw [hm, Nat.cast_mul, Nat.cast_ofNat] at hbudget
  field_simp at hbudget
  have hsub : (d:ℝ) - s ≤ ((d - I.card : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show d ≤ d - I.card + s by omega)
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(b*s))]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (jet_bound c I x K hc hn hx hpos) (by positivity)) ?_
  have him : (m:ℝ) = 4*d := by exact_mod_cast hm
  rw [inv_pow, ← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul, ← pow_add,
      ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_add, Nat.cast_mul, him]
  linarith only [hbudget, mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_right hsub hlK.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hlK.le]

end Capacity
