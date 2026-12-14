import Geometry.Entropy

/-! The two scales of Theorems 8.2 and 10.1.
Here m is the agreement advantage squared times the truth-table length. -/
namespace TensorLimits.Prediction
open TensorLimits.Entropy
noncomputable section

def scaleL (n e : ℕ) (m : ℝ) : ℝ :=
  max 1 (min (m / (⌈lg n⌉₊:ℝ))
    (max (lg (2+m)) (min (Real.sqrt m) (m / (1+e)))))

def scaleJ (n e r : ℕ) (m : ℝ) : ℝ :=
  max (scaleL n e m) (m / (lg (n+m) + e + (⌈lg (2+r)⌉₊:ℝ)))

theorem lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos (by norm_num)).le

theorem lg_two : lg 2 = 1 := div_self (Real.log_pos (by norm_num)).ne'

theorem lg_dyadic (s : ℕ) : lg ((2:ℝ)^s) = s := by
  unfold lg
  rw [Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

theorem log_le {n : ℕ} (hn : 0 < n) : (n.log2:ℝ) ≤ lg n := by
  rw [← lg_dyadic]
  exact lg_mono (by positivity) (by exact_mod_cast Nat.log2_self_le hn.ne')

theorem size_log (n s : ℕ) (hn : 2 ≤ n) : lg (↑n + ↑s) ≤ lg n + (s:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hs' : (s:ℝ) + 1 ≤ 2^s := by exact_mod_cast (show s+1 ≤ 2^s from Nat.lt_two_pow_self)
  have hs : (n:ℝ)+s ≤ n*2^s := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs' (by positivity : (0:ℝ) ≤ n))
    nlinarith
  apply (lg_mono (by positivity) hs).trans
  unfold lg
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,add_div,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

lemma cheap_log (s : ℕ) (hs : 0 < s) {m : ℝ} (hm : 0 ≤ m)
    (h : m ≤ 160 * ((s:ℝ) * s + (2:ℝ)^(2*s))) :
    lg (2 + m) ≤ 11 * s := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (s:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le
  have h2 := mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
  rw [←pow_add,←two_mul] at h2
  have h3 : (1:ℝ) ≤ (2:ℝ)^(2*s) := one_le_pow₀ (by norm_num)
  have hv : 2+m ≤ (2:ℝ)^(9+2*s) := by rw [pow_add]; norm_num; linarith
  apply (lg_mono (by positivity) hv).trans
  rw [lg_dyadic]
  push_cast
  linarith

theorem lower_L {n e s : ℕ} {m : ℝ} (hn : 2 ≤ n) (hs : 0 < s) (hm : 0 ≤ m)
    (h₁ : m ≤ 80 * ((s:ℝ)*(lg (n+s)+1) + (2:ℝ)^(2*s)))
    (h₂ : m ≤ 80 * ((s:ℝ)*(lg (n+s)+1) + s*((e:ℝ)+s))) :
    scaleL n e m ≤ 640*s := by
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hlog : 1 ≤ lg n := lg_two.symm.le.trans
    (lg_mono (by norm_num) (by exact_mod_cast hn))
  have hc : lg n ≤ (⌈lg n⌉₊:ℝ) := Nat.le_ceil _
  unfold scaleL
  apply max_le (by linarith)
  by_cases he : m ≤ 320*s*lg n
  · apply le_trans (min_le_left _ _)
    rw [div_le_iff₀ (by linarith : 0 < (⌈lg n⌉₊:ℝ))]
    nlinarith
  apply le_trans (min_le_right _ _)
  have hln := mul_le_mul_of_nonneg_left (size_log n s hn) (Nat.cast_nonneg (α:=ℝ) s)
  have hsln := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) s)
  have hq : m ≤ 160 * ((s:ℝ)*s + 2^(2*s)) := by linarith
  have hr : m ≤ 160 * ((s:ℝ)*e + 2*s*s) := by linarith
  apply max_le ((cheap_log _ hs hm hq).trans (by linarith))
  rcases le_total e s with h|h
  · apply le_trans (min_le_left _ _)
    rw [Real.sqrt_le_iff]
    have hl : (e:ℝ) ≤ s := by exact_mod_cast h
    exact ⟨by positivity,by nlinarith⟩
  · apply le_trans (min_le_right _ _)
    rw [div_le_iff₀ (by positivity)]
    have hl : (s:ℝ) ≤ e := by exact_mod_cast h
    nlinarith

theorem lower_J {n e r s : ℕ} {m : ℝ} (hn : 2 ≤ n) (hs : 0 < s) (hm : 0 ≤ m)
    (h₁ : m ≤ 80 * ((s:ℝ)*(lg (n+s)+1) + (2:ℝ)^(2*s)))
    (h₂ : m ≤ 80 * ((s:ℝ)*(lg (n+s)+1) + s*((e:ℝ)+s)))
    (h₃ : m ≤ 80 * ((s:ℝ)*(lg (n+s)+1) + s*((e:ℝ)+(lg (2+r)+1)))) :
    scaleJ n e r m ≤ 640*s := by
  refine max_le (lower_L hn hs hm h₁ h₂) ?_
  have hl : 1 ≤ lg (n+m) := lg_two.symm.le.trans
    (lg_mono (by norm_num) ((show (2:ℝ) ≤ n by exact_mod_cast hn).trans
      (le_add_of_nonneg_right hm)))
  have hc : lg (2+r) ≤ (⌈lg (2+r)⌉₊:ℝ) := Nat.le_ceil _
  have hv : 1 ≤ lg (n+m) + (e:ℝ) + (⌈lg (2+r)⌉₊:ℝ) :=
    (hl.trans (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  rw [div_le_iff₀ (by linarith)]
  have ht := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) s)
  rcases le_total m (s:ℝ) with h|h
  · linarith [show (0:ℝ) ≤ s by positivity]
  · have hk := lg_mono (by positivity) (add_le_add_right h (n:ℝ))
    have hu := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) s)
    have hz := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) s)
    linarith [show (0:ℝ) ≤ s by positivity]
end
end TensorLimits.Prediction
