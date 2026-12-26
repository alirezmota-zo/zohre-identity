import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The consecutive rational multiplier on the right line
Section 2. Explicit uniform magnitude and variation estimates.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Finset

variable {n D σ t u : ℝ}

def point (σ t : ℝ) : ℂ := σ + (t : ℂ) * Complex.I
def leftDen (n : ℝ) (z : ℂ) := (2*(n : ℂ)-1/2)-z
def rightDen (n : ℝ) (z : ℂ) := (2*((n : ℂ)-1)-1/2)+z
def kernel (n : ℝ) (z : ℂ) :=
  (n : ℂ) / leftDen n z - ((n : ℂ)-1) / rightDen n z

theorem kernel_identity {z : ℂ} (ha : leftDen n z ≠ 0) (hb : rightDen n z ≠ 0) :
    kernel n z = ((2*(n : ℂ)-1)*z - 1/2) / (leftDen n z * rightDen n z) := by
  unfold kernel
  field_simp
  unfold leftDen rightDen
  ring

theorem line_denominators (hn : 3 ≤ n) (hD : 2 ≤ D)
    (hσ : 0 ≤ σ ∧ σ ≤ 1) (ht : D ≤ t ∧ t ≤ 2*D) :
    n + D ≤ 2 * ‖leftDen n (point σ t)‖ ∧
    n + D ≤ 2 * ‖rightDen n (point σ t)‖ ∧ ‖point σ t‖ ≤ 3*D := by
  let z := point σ t
  have ha := Complex.re_le_norm (leftDen n z)
  have hb := Complex.re_le_norm (rightDen n z)
  have hc := Complex.abs_im_le_norm (leftDen n z)
  have hd := Complex.abs_im_le_norm (rightDen n z)
  have he := Complex.norm_le_abs_re_add_abs_im z
  have ht' : 0 ≤ t := by linarith [ht.1]
  have a : (leftDen n z).re = 2*n-1/2-σ := by simp [leftDen,z,point]
  have b : (rightDen n z).re = 2*(n-1)-1/2+σ := by simp [rightDen,z,point]
  have c : (leftDen n z).im = -t := by simp [leftDen,z,point]
  have d : (rightDen n z).im = t := by simp [rightDen,z,point]
  rw [a] at ha
  rw [b] at hb
  rw [c,abs_neg,abs_of_nonneg ht'] at hc
  rw [d,abs_of_nonneg ht'] at hd
  simp only [z, point, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero, Complex.add_im, Complex.mul_I_im,
    zero_add, abs_of_nonneg hσ.1, abs_of_nonneg ht'] at he
  exact ⟨by change _ ≤ 2*‖leftDen n z‖; linarith [ht.1,hσ.2],
    by change _ ≤ 2*‖rightDen n z‖; linarith [ht.1,hσ.1],
    he.trans (by linarith [ht.2,hσ.2])⟩

theorem kernel_bound (hn : 3 ≤ n) (hD : 2 ≤ D)
    (hσ : 0 ≤ σ ∧ σ ≤ 1) (ht : D ≤ t ∧ t ≤ 2*D) :
    ‖kernel n (point σ t)‖ ≤ 28*n*D/(n+D)^2 := by
  let z := point σ t
  obtain ⟨ha,hb,hz⟩ := line_denominators hn hD hσ ht
  have hna : 0 < ‖leftDen n z‖ := by unfold z; linarith
  have hnb : 0 < ‖rightDen n z‖ := by unfold z; linarith
  have hnp : 0 < n := by linarith
  have hdp : 0 < D := by linarith
  have he : ‖(2*(n : ℂ)-1)*z - 1/2‖ ≤ 7*n*D := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show (2*(n : ℂ)-1) = ((2*n-1:ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_div, norm_one,
      Complex.norm_ofNat]
    have ht' : ‖z‖ ≤ 3*D := hz
    nlinarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2*n-1 by linarith)]
  rw [kernel_identity (norm_pos_iff.mp hna) (norm_pos_iff.mp hnb), norm_div, norm_mul]
  apply (div_le_div_iff₀ (mul_pos hna hnb) (sq_pos_of_pos (by linarith))).mpr
  have hl := mul_le_mul ha hb (show 0 ≤ n+D by linarith) (by positivity)
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
    (by unfold z; nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 7*n*D by positivity)])

theorem frac_difference {a z w : ℂ} (hn : 3 ≤ n) (hd : 2 ≤ D)
    (ha : ‖a‖ ≤ n) (hz : n + D ≤ 2*‖z‖) (hw : n + D ≤ 2*‖w‖) :
    ‖a / z - a / w‖ ≤ 4*n/(n+D)^2 * ‖z-w‖ := by
  have hp : 0 < ‖z‖ := by linarith
  have hq : 0 < ‖w‖ := by linarith
  have ht : 0 < n+D := by linarith
  have he : a/z - a/w = a * (w-z) / (z*w) := by
    have h1 := norm_pos_iff.mp hp
    have h2 := norm_pos_iff.mp hq
    field_simp
  rw [he, norm_div, norm_mul, norm_mul, norm_sub_rev, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (mul_pos hp hq) (sq_pos_of_pos ht)).mpr
  have h1 := mul_le_mul hz hw ht.le (by positivity)
  have h2 := mul_le_mul_of_nonneg_right ha (norm_nonneg (z-w))
  nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (n+D)),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ n * ‖z-w‖ from
      mul_nonneg (by linarith) (norm_nonneg _))]

/-- This Lipschitz estimate gives total variation at most 8nD/(n+D)^2
by summing over any increasing partition of [D,2D]. -/
theorem kernel_variation (hn : 3 ≤ n) (hD : 2 ≤ D) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (ht : D ≤ t ∧ t ≤ 2*D) (hu : D ≤ u ∧ u ≤ 2*D) :
    ‖kernel n (point σ t) - kernel n (point σ u)‖ ≤ 8*n/(n+D)^2 * |t-u| := by
  obtain ⟨ha,hb,_⟩ := line_denominators hn hD hσ ht
  obtain ⟨hc,hd,_⟩ := line_denominators hn hD hσ hu
  have h1 := frac_difference hn hD (show ‖(n:ℂ)‖ ≤ n by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]) ha hc
  have h2 := frac_difference hn hD (show ‖(n:ℂ)-1‖ ≤ n by
    rw [show (n:ℂ)-1 = ((n-1:ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith) hb hd
  have he : ‖point σ t - point σ u‖ = |t-u| := by
    rw [show point σ t - point σ u = (((t-u:ℝ) : ℂ))*Complex.I by
      unfold point; push_cast; ring, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [show leftDen n (point σ t) - leftDen n (point σ u) =
    -(point σ t - point σ u) by unfold leftDen; ring, norm_neg, he] at h1
  rw [show rightDen n (point σ t) - rightDen n (point σ u) =
    point σ t - point σ u by unfold rightDen; ring, he] at h2
  unfold kernel
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

#print axioms kernel_identity
#print axioms line_denominators
#print axioms kernel_bound
#print axioms frac_difference
#print axioms kernel_variation
end Voros
