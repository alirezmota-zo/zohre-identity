import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The exact worst-case comparison. The variables v, r and x are
t⁻², δ²/t² and (1/4+u)v. The integration variable is u ∈ [0,2].
-/
noncomputable section
namespace Zohre.Sharp
open MeasureTheory Set intervalIntegral
set_option maxHeartbeats 2000000

def den (x r : ℝ) := (1+x)^2 + 2*(1-x)*r + r^2
def K (x r : ℝ) := (2-2*x+r) / ((1+x)^2 * den x r) + 8 / (den x r)^2
def X (v u : ℝ) := (1/4+u)*v
def kernel (v r u : ℝ) := (2-u)*K (X v u) r
def mean (v r : ℝ) := ∫ u in (0:ℝ)..2, kernel v r u

variable {x y r s v w a b : ℝ}
private theorem den_one (hx : x ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) : 1 ≤ den x r := by
  unfold den
  nlinarith [hx.1, hx.2, mul_nonneg (sub_nonneg.mpr hx.2) hr, sq_nonneg r, sq_nonneg x]

theorem dec_x (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
    (hr : r ∈ Icc (0:ℝ) (1/9)) : K y r ≤ K x r := by
  have dp : 0 < den x r := lt_of_lt_of_le zero_lt_one (den_one ⟨hx,h.trans hy⟩ hr.1)
  have d : den x r ≤ den y r := by
    unfold den
    nlinarith [hr.2, mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2+x+y-2*r by linarith [hr.2])]
  unfold K
  exact add_le_add (div_le_div₀ (by linarith [hr.1]) (by linarith)
    (by positivity) (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      d dp.le (sq_nonneg _))) (div_le_div₀ (by norm_num) le_rfl (by positivity)
      (pow_le_pow_left₀ dp.le d 2))

private theorem den_inc (hx : x ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (h : r ≤ s) :
    den x r ≤ den x s := by
  unfold den
  nlinarith [hx.2, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-2*x+s+r by linarith [hx.2])]

private theorem first (hx : x ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (h : r ≤ s) :
    (2-2*x+s)/((1+x)^2*den x s) - (2-2*x+r)/((1+x)^2*den x r) ≤ s-r := by
  have hp : 1 ≤ (1+x)^2 * den x r := one_le_mul_of_one_le_of_one_le
    (by nlinarith [hx.1, sq_nonneg x]) (den_one hx hr)
  have dp : 0 < (1+x)^2 * den x r := by linarith
  calc
    _ ≤ (2-2*x+s)/((1+x)^2*den x r) - (2-2*x+r)/((1+x)^2*den x r) :=
      sub_le_sub (div_le_div₀ (by linarith [hx.2]) le_rfl dp
        (mul_le_mul_of_nonneg_left (den_inc hx hr h) (sq_nonneg _))) le_rfl
    _ = (s-r)/((1+x)^2*den x r) := by rw [← sub_div]; ring
    _ ≤ s-r := div_le_self (by linarith) hp

theorem diff (hx : x ∈ Icc (0:ℝ) 1) (hr : 0 ≤ r) (h : r ≤ s) :
    K x s - K x r ≤ s-r := by
  have dp : 0 < den x r := lt_of_lt_of_le zero_lt_one (den_one hx hr)
  have e : 8/(den x s)^2 ≤ 8/(den x r)^2 :=
    div_le_div₀ (by norm_num) le_rfl (by positivity) (pow_le_pow_left₀ dp.le (den_inc hx hr h) 2)
  unfold K
  linarith only [first hx hr h,e]

def gain : ℝ := 64/3 * (9/13)^6

theorem strong_diff (hx : x ∈ Icc (0:ℝ) (1/3)) (hr : 0 ≤ r) (h : r ≤ s) (hs : s ≤ 1/9) :
    K x s - K x r ≤ (1-gain)*(s-r) := by
  have xx : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have dp : 0 < den x r := lt_of_lt_of_le zero_lt_one (den_one xx hr)
  have d := den_inc xx hr h
  have ds : 0 < den x s := dp.trans_le d
  have dx : den x s ≤ (13/9)^2 := by
    unfold den
    nlinarith [hx.1, hx.2, mul_nonneg hx.1 (hr.trans h),
      pow_le_pow_left₀ (show 0 ≤ 1+x+s by linarith [hx.1])
        (show 1+x+s ≤ 13/9 by linarith [hx.2]) 2]
  have dy : 4/3*(s-r) ≤ den x s - den x r := by
    unfold den
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2/3-2*x+s+r by linarith [hx.2])]
  have factor : 8/(den x r)^2 - 8/(den x s)^2 =
      8*(den x s-den x r)*(1/den x r+1/den x s)/(den x r*den x s) := by
    field_simp
    ring
  have e : gain*(s-r) ≤ 8/(den x r)^2 - 8/(den x s)^2 := by
    rw [factor]
    have uu : 0 < (13/9:ℝ)^2 := by norm_num
    calc
      _ = 8*(4/3*(s-r))*(1/(13/9)^2+1/(13/9)^2)/((13/9)^2*(13/9)^2) := by unfold gain; ring
      _ ≤ _ := by
        have pos : 0 ≤ s-r := sub_nonneg.mpr h
        apply div_le_div₀
        · have hd : 0 ≤ den x s-den x r := sub_nonneg.mpr d
          positivity
        · have hd : 0 ≤ den x s-den x r := sub_nonneg.mpr d
          exact mul_le_mul (mul_le_mul_of_nonneg_left dy (by norm_num))
            (add_le_add (one_div_le_one_div_of_le dp (d.trans dx)) (one_div_le_one_div_of_le ds dx))
            (by positivity) (by positivity)
        · positivity
        · exact mul_le_mul (d.trans dx) dx ds.le uu.le
  unfold K
  linarith only [first xx hr h,e]


private theorem x_in (hv : v ∈ Icc (0:ℝ) (4/9)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 2) :
    X v u ∈ Icc (0:ℝ) 1 := by
  unfold X
  constructor
  · exact mul_nonneg (by linarith [hu.1]) hv.1
  · nlinarith [mul_le_mul (show 1/4+u ≤ 9/4 by linarith [hu.2]) hv.2 hv.1 (by norm_num)]

private theorem int_kernel (hv : v ∈ Icc (0:ℝ) (4/9)) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) : IntervalIntegrable (kernel v r) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  apply continuousOn_of_forall_continuousAt
  intro u hu
  have xi := x_in hv (u:=u) ⟨ha.trans hu.1,hu.2.trans hb⟩
  have dp : 0 < den (X v u) r := lt_of_lt_of_le zero_lt_one (den_one xi hr)
  have xp : 0 < 1+X v u := by linarith [xi.1]
  have cx : ContinuousAt (X v) u := by unfold X; fun_prop
  have cd : ContinuousAt (fun t => den (X v t) r) u := by unfold den; fun_prop
  unfold kernel K
  apply ContinuousAt.mul (by fun_prop)
  apply ContinuousAt.add
  · exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (show (1+X v u)^2 * den (X v u) r ≠ 0 by positivity)
  · exact ContinuousAt.div continuousAt_const (by fun_prop)
      (show (den (X v u) r)^2 ≠ 0 by positivity)

private theorem linear (a b d : ℝ) :
    (∫ u in a..b, (2-u)*d) = (2*(b-a)-(b^2-a^2)/2)*d := by
  have hc : IntervalIntegrable (fun _ : ℝ => (2:ℝ)) volume a b := continuous_const.intervalIntegrable a b
  have hi : IntervalIntegrable (fun u : ℝ => u) volume a b := continuous_id.intervalIntegrable a b
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hc hi,
    intervalIntegral.integral_const, _root_.integral_id, smul_eq_mul]
  ring

theorem dec_v (hv : 0 ≤ v) (h : v ≤ w) (hw : w ≤ 4/9)
    (hr : r ∈ Icc (0:ℝ) (1/9)) : mean w r ≤ mean v r := by
  have v0 : v ∈ Icc (0:ℝ) (4/9) := ⟨hv,h.trans hw⟩
  have w0 : w ∈ Icc (0:ℝ) (4/9) := ⟨hv.trans h,hw⟩
  exact intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    (int_kernel w0 hr.1 le_rfl (by norm_num) le_rfl)
    (int_kernel v0 hr.1 le_rfl (by norm_num) le_rfl) (fun u hu =>
      mul_le_mul_of_nonneg_left (dec_x (x_in v0 hu).1
      (mul_le_mul_of_nonneg_left h (by linarith [hu.1])) (x_in w0 hu).2 hr)
        (sub_nonneg.mpr hu.2))

private theorem integral_comparison (hv : v ∈ Icc (0:ℝ) (4/9)) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) (d : ℝ)
    (hd : ∀ u ∈ Icc a b, K (X v u) s - K (X v u) r ≤ d) :
    (∫ u in a..b, kernel v s u) - (∫ u in a..b, kernel v r u) ≤
      (2*(b-a)-(b^2-a^2)/2)*d := by
  have fs := int_kernel hv hs ha hab hb
  have fr := int_kernel hv hr ha hab hb
  rw [← linear, ← intervalIntegral.integral_sub fs fr]
  apply intervalIntegral.integral_mono_on hab (fs.sub fr)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  intro u hu
  unfold kernel
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hd u hu) (sub_nonneg.mpr (hu.2.trans hb))

theorem dec_r (hv : v ∈ Icc (0:ℝ) (4/9)) (hr : 0 ≤ r) (h : r ≤ s) (hs : s ≤ 1/9) :
    mean v s - mean v r ≤ -(266614/4826809)*(s-r) := by
  have h₁ := integral_comparison hv hr (hr.trans h) (a:=0) (b:=1/2)
    le_rfl (by norm_num) (by norm_num) ((1-gain)*(s-r)) (by
      intro u hu
      have xu : X v u ∈ Icc (0:ℝ) (1/3) := by
        refine ⟨(x_in hv (u:=u) ⟨hu.1,by linarith [hu.2]⟩).1,?_⟩
        unfold X
        nlinarith [mul_le_mul (show 1/4+u ≤ 3/4 by linarith [hu.2]) hv.2 hv.1 (by norm_num)]
      exact strong_diff xu hr h hs)
  have h₂ := integral_comparison hv hr (hr.trans h) (a:=1/2) (b:=2)
    (by norm_num) (by norm_num) le_rfl (s-r) (by
      intro u hu
      exact diff (x_in hv (u:=u) ⟨by linarith [hu.1],hu.2⟩) hr h)
  have split (p : ℝ) (hp : 0 ≤ p) := intervalIntegral.integral_add_adjacent_intervals
    (int_kernel hv hp (a:=0) (b:=1/2) le_rfl (by norm_num) (by norm_num))
    (int_kernel hv hp (a:=1/2) (b:=2) (by norm_num) (by norm_num) le_rfl)
  unfold mean
  rw [← split s (hr.trans h), ← split r hr]
  unfold gain at h₁
  linarith only [h₁,h₂]

/-- If v=1/t², w=1/T² and r=δ²/t², the minimum is attained at t=T and δ²=1/4. -/
theorem sharp_interval (hv : 0 ≤ v) (h : v ≤ w) (hw : w ≤ 4/9)
    (hr : 0 ≤ r) (hrv : r ≤ v/4) :
    mean w (w/4) ≤ mean v r ∧ mean v r ≤ 20 := by
  have dec (p t : ℝ) (hp : p ∈ Icc (0:ℝ) (4/9)) (ht : 0 ≤ t) (htr : t ≤ 1/9) :
      mean p t ≤ mean p 0 := by
    linarith [dec_r hp (r:=0) le_rfl ht htr]
  have top : mean 0 0 = 20 := by
    have k : kernel 0 0 = fun u => (2-u)*10 := by
      funext u
      unfold kernel K X den
      norm_num
    unfold mean
    rw [k, linear]
    norm_num
  have hs : r ≤ 1/9 := by linarith
  constructor
  · have e := dec_r (v:=w) ⟨by linarith,hw⟩ hr (show r ≤ w/4 by linarith) (by linarith)
    linarith [dec_v hv h hw ⟨hr,hs⟩]
  · exact (dec v r ⟨hv,h.trans hw⟩ hr hs).trans ((dec_v (v:=0) le_rfl hv (h.trans hw)
      (r:=0) ⟨le_rfl,by norm_num⟩).trans top.le)

#print axioms sharp_interval
#check sharp_interval
end Zohre.Sharp

