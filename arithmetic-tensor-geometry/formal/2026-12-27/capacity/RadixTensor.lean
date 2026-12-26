import RadixProduct
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-! One rational pure tensor with a common binary grid. -/
namespace Descending
open Finset
variable {I S Z : Type} [Fintype S]

omit [Fintype S] in
theorem power_sum {b : ℚ} (hb : b ≠ 0) (u : S → ℤ) (A : Finset S) :
    (∏ s ∈ A, b ^ u s) = b ^ (∑ s ∈ A, u s) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ hb]

theorem factor [Nonempty S] (x : I → S → Z) (A D : S → Z → ℤ)
    (a : I → ℕ) (ha : ∀ i, ∑ s, A s (x i s) = (a i : ℤ))
    (B w : ℤ) (hB : 0 < B) (R : ℕ) :
    ∃ u : S → Z → ℚ, ∀ i,
      (B:ℚ)^(2*R) * (∏ s, u s (x i s)) = (numerator x D B w R (a i) i : ℚ) := by
  classical
  let s₀ : S := Classical.arbitrary S
  let W := fun s z => 1+w*B^R*D s z
  let b := (B:ℚ)
  have hb : b ≠ 0 := by unfold b; exact_mod_cast hB.ne'
  refine ⟨fun s z => (if s = s₀ then (b^(2*R))⁻¹ else 1) *
    (b ^ A s z * (W s z : ℚ)), ?_⟩
  intro i
  rw [prod_mul_distrib, prod_mul_distrib, power_sum hb, ha, zpow_natCast]
  have hc : (∏ s : S, if s = s₀ then (b^(2*R))⁻¹ else 1) = (b^(2*R))⁻¹ := by simp
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb), one_mul]
  unfold numerator
  rw [Int.cast_mul, Int.cast_pow, Int.cast_prod]

theorem error_cast {B w T Y g : ℤ} {r : ℕ} {z : ℚ}
    (hb : 0 < B) (hz : (B:ℚ)^r * z = (Y:ℚ))
    (he : B * |B^r*(T+w*g)-Y| ≤ (w+1)*B^r) :
    |(T:ℚ) - (z + (w:ℚ)*(-g:ℤ))| ≤ ((w:ℚ)+1)/B := by
  have hB : (0 : ℚ) < B := by exact_mod_cast hb
  have hi : (B:ℚ)*|(B:ℚ)^r*((T:ℚ)+(w:ℚ)*(g:ℚ))-(Y:ℚ)| ≤ ((w:ℚ)+1)*(B:ℚ)^r := by
    exact_mod_cast he
  rw [← hz, ← mul_sub, abs_mul, abs_of_pos (pow_pos hB _)] at hi
  rw [Int.cast_neg, show (T:ℚ) - (z + (w:ℚ)* -(g:ℚ)) = T+w*(g:ℚ)-z by ring]
  apply (le_div_iff₀ hB).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hB r)).mp
  linarith

/-- Arbitrary target integers on the marked rows, zero elsewhere.
The modulus need not be even. Reverse level k means original address R−1−k. -/
theorem one_product [Nonempty S] (x : I → S → Z) (A : S → Z → ℤ)
    (a k : I → ℕ) (R f : ℕ) (T : I → ℤ) (w : ℤ) (hw : 0 < w)
    (ha : ∀ i, ∑ s, A s (x i s) = (a i : ℤ))
    (hk : ∀ i, a i + k i + 1 = R)
    (marked : ℕ → Prop) (h : Admissible x k marked (2^f) T) :
    ∃ u : S → Z → ℚ, ∀ i, ∃ y g : ℤ,
      (2:ℚ)^(2*R*f) * (∏ s, u s (x i s)) = y ∧
      |(T i:ℚ) - ((∏ s, u s (x i s)) + (w:ℚ)*g)| ≤ ((w:ℚ)+1)/2^f := by
  let B := (2:ℤ)^f
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨D,_,hD⟩ := interpolate x k marked T f hw h R
  obtain ⟨u,hu⟩ := factor x A D a ha B w hb R
  refine ⟨u,?_⟩
  intro i
  obtain ⟨g,hg⟩ := integer_error (B := B) (by omega) (hk i) i (hD i (by have := hk i; omega))
  refine ⟨numerator x D B w R (a i) i, -g, ?_, ?_⟩
  · rw [mul_comm (2*R), pow_mul]
    simpa only [B, Int.cast_pow, Int.cast_ofNat] using hu i
  · simpa only [B, Int.cast_pow, Int.cast_ofNat] using error_cast hb (hu i) hg

#print axioms power_sum
#print axioms factor
#print axioms error_cast
#print axioms one_product
end Descending

namespace Descending
variable {I S Z : Type} [Fintype S]
theorem address_interpolation [Nonempty S] (x : I → S → Z) (A : S → Z → ℤ)
    (a k : I → ℕ) (R f : ℕ) (T : I → ℤ) (w : ℤ) (hw : 0 < w)
    {K : ℝ} (hK : 0 < K) (hf : 4 * (w:ℝ) * K ≤ 2^f)
    (ha : ∀ i, ∑ s, A s (x i s) = (a i : ℤ))
    (hk : ∀ i, a i + k i + 1 = R)
    (marked : ℕ → Prop) (h : Admissible x k marked (2^f) T) :
    ∃ u : S → Z → ℚ, ∀ i, ∃ y g : ℤ,
      (2:ℚ)^(2*R*f) * (∏ s, u s (x i s)) = y ∧
      |(T i:ℝ) - ((↑(∏ s, u s (x i s)) : ℝ) + (w:ℝ)*g)| < K⁻¹ := by
  obtain ⟨u,hu⟩ := one_product x A a k R f T w hw ha hk marked h
  refine ⟨u,?_⟩
  intro i
  obtain ⟨y,g,hg,he⟩ := hu i
  refine ⟨y,g,hg,?_⟩
  have hr : |(T i:ℝ) - ((↑(∏ s, u s (x i s)) : ℝ) + (w:ℝ)*g)| ≤
      ((w:ℝ)+1)/2^f := by exact_mod_cast he
  apply hr.trans_lt
  rw [← one_div, div_lt_div_iff₀ (by positivity) hK, one_mul]
  have h1 : (w : ℝ)+1 < 4*w := by exact_mod_cast (by omega : w+1 < 4*w)
  exact (mul_lt_mul_of_pos_right h1 hK).trans_le hf
#print axioms address_interpolation
end Descending
