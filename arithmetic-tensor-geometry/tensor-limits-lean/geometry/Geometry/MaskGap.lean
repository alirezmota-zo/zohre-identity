import Geometry.ErrorMinorCuts

/-! The real case of Theorem 7.1. A large modulus and the independent budget
give both determinant inequalities at the first forbidden order s+1. -/
namespace TensorLimits.ErrorMinor

theorem large_gap {b M s : ℕ} {w : ℤ} (hw : 2 ≤ w)
    (hl : 4 * lg (2+(s:ℝ)) ≤ lg (w:ℝ))
    (hc : 2*((M:ℝ)*(1+(b:ℝ)/lg (w:ℝ))) ≤ s) :
    4*((s+1:ℕ):ℝ) ≤ (w:ℝ) ∧ ((((2^b*w.toNat)^M:ℕ):ℝ))^2 < (w:ℝ)^(s+1) := by
  have hw₂ : (2:ℝ) ≤ w := by exact_mod_cast hw
  have hw₁ : (1:ℝ) < w := by linarith
  have hw₀ : (0:ℝ) < w := by linarith
  have hwlog := Real.log_pos hw₁
  constructor
  · have hpow : (2+(s:ℝ))^4 ≤ (w:ℝ) := by
      apply (Real.log_le_log_iff (by positivity) hw₀).mp
      rw [Real.log_pow]
      unfold lg at hl
      rw [← mul_div_assoc] at hl
      norm_num
      exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hl
    rw [Nat.cast_succ]
    calc
      _ ≤ (2+(s:ℝ))^2 := by nlinarith [sq_nonneg (s:ℝ)]
      _ ≤ (2+(s:ℝ))^4 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) s]) (by decide)
      _ ≤ _ := hpow
  · have hn : (w.toNat:ℝ) = (w:ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ w)]
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hn]
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) hw₀.ne',
        Real.log_pow,Real.log_pow,Nat.cast_succ s,Nat.cast_ofNat]
    unfold lg at hc
    rw [div_div_eq_mul_div] at hc
    have hm := mul_le_mul_of_nonneg_right hc hwlog.le
    rw [mul_assoc,mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hwlog.ne'] at hm
    linarith only [hm,hwlog]

end TensorLimits.ErrorMinor
