import Geometry.JointLower
/-! The complete-recovery lower estimate in equation (10.1). -/
namespace TensorLimits.Prediction
open TensorLimits.Entropy TensorLimits.Shapes
noncomputable section

def completeScale (n e r : ℕ) : ℝ :=
  max (n:ℝ) (max (min (Real.sqrt (2^n)) (2^n / (1 + (e:ℝ))))
    (2^n / ((n:ℝ)+e+(⌈lg (2+r)⌉₊:ℝ))))

lemma quad_le_exp (n : ℕ) (hn : 4 ≤ n) : (n:ℝ)^2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℝ) n]
    push_cast
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

lemma exact_cost (n e r : ℕ) (hn : 4 ≤ n) :
    completeScale n e r ≤ 4*scaleJ n e r ((1/2)^2 * 2^n) := by
  let m := (1/2:ℝ)^2 * 2^n
  have hm : 0 < m := by unfold m; positivity
  have hD : 4*m = 2^n := by unfold m; ring
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := quad_le_exp n hn
  have hs : (n:ℝ) ≤ Real.sqrt (2^n) := Real.le_sqrt_of_sq_le h₂
  have hlog : 1 ≤ lg n := lg_two.symm.le.trans (lg_mono (by norm_num) (by linarith))
  have hh : (⌈lg n⌉₊:ℝ) ≤ n := by
    exact_mod_cast (Nat.ceil_le.mpr ((lg_mono (by positivity)
      (show (n:ℝ) ≤ (2:ℝ)^n by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le)).trans
        (lg_dyadic n).le))
  have he : Real.sqrt (2^n) ≤ 4 * (m / (⌈lg n⌉₊:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by linarith [Nat.le_ceil (lg n)] : 0 < (⌈lg n⌉₊:ℝ))]
    apply (mul_le_mul_of_nonneg_left (hh.trans hs) (Real.sqrt_nonneg _)).trans
    rw [Real.mul_self_sqrt (by positivity),hD]
  have hx : (n:ℝ) ≤ 4 * lg (2+m) := by
    have hu := lg_mono (by positivity : (0:ℝ) < 2^n)
      (show (2:ℝ)^n ≤ 2^2 * (2+m) by linarith)
    rw [lg_dyadic, lg, Real.log_mul (by positivity) (by positivity), add_div,
      Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne'] at hu
    unfold lg
    norm_num at hu
    linarith
  have hy : Real.sqrt (2^n) ≤ 4*Real.sqrt m := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt hm.le]⟩
  have hz : lg (n+m) ≤ n := by
    apply le_trans _ (lg_dyadic n).le
    exact lg_mono (by positivity) (by nlinarith)
  have hv : 1 ≤ lg (n+m) := lg_two.symm.le.trans (lg_mono (by norm_num) (by linarith))
  unfold completeScale scaleJ scaleL
  apply max_le
  · apply le_trans _ (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans
        (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    exact le_min (hs.trans he)
      (hx.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  apply max_le
  · apply le_trans _ (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans
        (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ((min_le_left _ _).trans he) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_min_of_nonneg _ _ (by norm_num),← mul_div_assoc]
    exact min_le_min hy (le_of_eq (congrArg (fun t : ℝ => t / (1+e)) hD.symm))
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 4))
    rw [← mul_div_assoc]
    change _ ≤ 4*m / (lg (n+m) + e + (⌈lg (2+r)⌉₊:ℝ))
    rw [hD]
    have hlg : 0 < lg (n+m) := by linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem equation_10_1_lower (n : ℕ) (hn : 4 ≤ n) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, ∀ (s b r : ℕ) (w : ℤ) (K : ℚ),
        w % 2 = 0 → 2 < K → succeeds T s b r (1/2) w K →
        completeScale n (min b r) r ≤ 2560*s := by
  obtain ⟨bad,hb,h⟩ := theorem_10_1_lower n (by omega)
  refine ⟨bad,hb,?_⟩
  intro T ht s b r w K hw hk hs
  have hu := h T ht s b r (1/2) w K (by norm_num) le_rfl hw hk hs
  apply le_trans (exact_cost n _ _ hn)
  linarith
end
end TensorLimits.Prediction
