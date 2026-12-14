import ZohrePhoton
import SharpKernel

/-!
# The loss is the integral, including at zero displacement

The dimensionless variables are v = 4/y = 1/t² and r = b/y = δ²/t².
The integrated weight v²r equals the cost. No division by a displacement
occurs in the identity. At the extremal point b=1 the cost is positive.
-/
noncomputable section
namespace Zohre.Sharp
open MeasureTheory Set Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def phi (v r u : ℝ) := log (den (X v u) r)/2 - log (1+X v u)
def slope (v r u : ℝ) :=
  v * ((1+X v u-r)/den (X v u) r - 1/(1+X v u))
def primitive (v r u : ℝ) := phi v r u + (2-u) * slope v r u

variable {v r u y b h : ℝ}

private theorem dX (v u : ℝ) : HasDerivAt (X v) v u := by
  unfold X
  exact (((hasDerivAt_id' u).const_add (1/4)).mul_const v).congr_deriv (by ring)

private theorem dden (v r u : ℝ) :
    HasDerivAt (fun t => den (X v t) r) (2*v*(1+X v u-r)) u := by
  have du := dX v u
  unfold den
  apply (((((du.const_add 1).pow 2).add
    (((du.const_sub 1).const_mul 2).mul_const r))).add_const (r^2)).congr_deriv
  ring

private theorem algebra {x r v : ℝ} (hp : 0 < 1+x) (hd : 0 < den x r) :
    v * ((v * den x r - (1+x-r)*(2*v*(1+x-r)))/(den x r)^2 -
      (0 * (1+x) - 1*v)/(1+x)^2) = v^2*r*K x r := by
  unfold K
  field_simp
  unfold den
  ring

private theorem dprim (hp : 0 < 1+X v u) (hd : 0 < den (X v u) r) :
    HasDerivAt (primitive v r) (v^2*r*kernel v r u) u := by
  have dp : HasDerivAt (phi v r) (slope v r u) u := by
    unfold phi
    apply ((((dden v r u).log hd.ne').div_const 2).sub
      (((dX v u).const_add 1).log hp.ne')).congr_deriv
    unfold slope
    ring
  have ds : HasDerivAt (slope v r) (v^2*r*K (X v u) r) u := by
    unfold slope
    have df := (((dX v u).const_add 1).sub_const r).div (dden v r u) hd.ne'
    have dg := (hasDerivAt_const u (1:ℝ)).div ((dX v u).const_add 1) hp.ne'
    exact ((df.sub dg).const_mul v).congr_deriv (algebra hp hd)
  unfold primitive
  apply (dp.add (((hasDerivAt_id' u).const_sub 2).mul ds)).congr_deriv
  unfold kernel
  ring

private theorem denom (hv : v ∈ Icc (0:ℝ) (4/9)) (hr : 0 ≤ r) (hu : u ∈ Icc (0:ℝ) 2) :
    0 < 1+X v u ∧ 0 < den (X v u) r := by
  have xp : 0 ≤ X v u := mul_nonneg (by linarith [hu.1]) hv.1
  have xb : X v u ≤ 1 := by
    unfold X
    nlinarith [mul_le_mul (show 1/4+u ≤ 9/4 by linarith [hu.2]) hv.2 hv.1 (by norm_num)]
  refine ⟨by linarith, ?_⟩
  unfold den
  nlinarith [mul_nonneg (sub_nonneg.mpr xb) hr, sq_nonneg r, sq_nonneg (X v u)]

theorem integral_identity (hv : v ∈ Icc (0:ℝ) (4/9)) (hr : 0 ≤ r) :
    v^2*r*mean v r = phi v r 2 - phi v r 0 - 2*slope v r 0 := by
  have hint : IntervalIntegrable (fun u => v^2*r*kernel v r u) volume 0 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    apply continuousOn_of_forall_continuousAt
    intro u hu
    obtain ⟨xp,dp⟩ := denom hv hr hu
    have cx := (dX v u).continuousAt
    have cd := (dden v r u).continuousAt
    unfold kernel K
    apply continuousAt_const.mul
    apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.add
    · exact ContinuousAt.div (by fun_prop) (by fun_prop)
        (show (1+X v u)^2 * den (X v u) r ≠ 0 by positivity)
    · exact ContinuousAt.div continuousAt_const (by fun_prop)
        (show (den (X v u) r)^2 ≠ 0 by positivity)
  have hD : ∀ u ∈ uIcc (0:ℝ) 2, HasDerivAt (primitive v r) (v^2*r*kernel v r u) u := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    intro u hu
    exact dprim (denom hv hr hu).1 (denom hv hr hu).2
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hint
  rw [intervalIntegral.integral_const_mul] at e
  unfold primitive at e
  unfold mean
  rw [e]
  ring

private theorem mv (hy : 0 < y) :
    X (4/y) 0 = 1/y ∧ X (4/y) 2 = 9/y ∧
      den (X (4/y) 0) (b/y) = mm y b / y^2 ∧
      den (X (4/y) 2) (b/y) = nn y b / y^2 := by
  unfold X den mm nn
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

private theorem endpoints (hy : 0 < y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    phi (4/y) (b/y) 2 - phi (4/y) (b/y) 0 = log (ratio y b)/2 ∧
    -(2*slope (4/y) (b/y) 0) = adj y b := by
  obtain ⟨x0,x2,m,n⟩ := mv (b:=b) hy
  have mp := mm_pos hy hb hb'
  have np := nn_pos hy hb hb'
  have h1 : 1+1/y = (y+1)/y := by field_simp
  have h9 : 1+9/y = (y+9)/y := by field_simp
  constructor
  · unfold phi ratio
    rw [m,n,x0,x2,h1,h9]
    simp only [log_div (by positivity : mm y b ≠ 0) (by positivity : y^2 ≠ 0),
      log_div (by positivity : nn y b ≠ 0) (by positivity : y^2 ≠ 0),
      log_div (by positivity : y+1 ≠ 0) hy.ne',
      log_div (by positivity : y+9 ≠ 0) hy.ne',
      log_div (by positivity : (y+1)^2 * nn y b ≠ 0) (by positivity : (y+9)^2 * mm y b ≠ 0),
      log_mul (by positivity : (y+1)^2 ≠ 0) np.ne',
      log_mul (by positivity : (y+9)^2 ≠ 0) mp.ne', log_pow]
    push_cast
    ring
  · unfold slope adj
    rw [m,x0,h1]
    field_simp
    ring

theorem loss_eq_mean (hy : 9 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    loss y b = cost y b * mean (4/y) (b/y) := by
  have hp : 0 < y := by linarith
  have hv : 4/y ∈ Icc (0:ℝ) (4/9) :=
    ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy⟩
  have e := integral_identity hv (show 0 ≤ b/y by positivity)
  have c : (4/y)^2*(b/y) = cost y b := by unfold cost; ring
  obtain ⟨e₀,e₁⟩ := endpoints hp hb hb'
  rw [c,e₀,sub_eq_add_neg,e₁] at e
  exact e.symm


/-- Argument h here is 4H². -/
def coeff (h : ℝ) :=
  h^3/16 * (log ((h+1)^2*(h+16)/(h*(h+9)^2))/2 + 24/((h+1)*(h+4)))

theorem endpoint (hh : 9 ≤ h) : mean (4/h) (4/h/4) = coeff h := by
  have hp : 0 < h := by linarith
  have a : adj h 1 = 24/((h+1)*(h+4)) := by
    have m := mm_pos (y:=h) hp (b:=1) (by norm_num) le_rfl
    unfold adj
    field_simp
    unfold mm
    ring
  have R : ratio h 1 = (h+1)^2*(h+16)/(h*(h+9)^2) := by
    have m := mm_pos (y:=h) hp (b:=1) (by norm_num) le_rfl
    unfold ratio
    field_simp
    unfold mm nn
    ring
  have e := loss_eq_mean hh (b:=1) (by norm_num) le_rfl
  unfold loss cost at e
  rw [R,a] at e
  unfold coeff
  rw [show (4/h/4:ℝ) = 1/h by ring, e]
  field_simp

theorem term_sharp (hh : 9 ≤ h) (hy : h ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    coeff h * cost y b ≤ loss y b ∧ loss y b ≤ 20 * cost y b := by
  have yp : 0 < y := by linarith
  have hp : 0 < h := by linarith
  have lr := sharp_interval (v:=4/y) (w:=4/h) (r:=b/y) (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) hp hy)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh) (by positivity)
    (by rw [show (4/y/4:ℝ) = 1/y by ring]; exact div_le_div_of_nonneg_right hb' yp.le)
  rw [endpoint hh] at lr
  rw [loss_eq_mean (hh.trans hy) hb hb', mul_comm (cost y b)]
  have cp : 0 ≤ cost y b := by unfold cost; positivity
  exact ⟨mul_le_mul_of_nonneg_right lr.1 cp, mul_le_mul_of_nonneg_right lr.2 cp⟩

theorem attained (hh : 9 ≤ h) : loss h 1 = coeff h * cost h 1 ∧ 0 < cost h 1 := by
  have hp : 0 < h := by linarith
  constructor
  · rw [loss_eq_mean hh (b:=1) (by norm_num) le_rfl, ← endpoint hh,
        show (4/h/4:ℝ) = 1/h by ring, mul_comm]
  · unfold cost
    positivity

theorem coeff_pos (hh : 9 ≤ h) : 0 < coeff h := by
  obtain ⟨e,p⟩ := attained hh
  have t := (pointwise hh (b:=1) (by norm_num) le_rfl).1
  rw [e] at t
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) (le_of_mul_le_mul_right t p)

theorem sharp_sum {ι : Type*} {z : ι → ℂ} (hz : RangeData z) (hh : 9 ≤ h)
    (cut : ∀ i, Y (z i) < h → (z i).re = 1/2) :
    coeff h * W z ≤ L z ∧ L z ≤ 20 * W z := by
  refine ⟨?_,(bounds hz).2⟩
  unfold W L
  rw [← tsum_mul_left]
  refine ((weights_sum hz).mul_left _).tsum_le_tsum ?_ (defects_sum hz)
  intro i
  by_cases c : h ≤ Y (z i)
  · rw [weight_eq]
    exact (term_sharp hh c (B_nonneg _) (hz.strip i)).1
  · have e : weight (z i) = 0 := by
      unfold weight
      rw [cut i (lt_of_not_ge c), sub_self]
      norm_num
    rw [e, mul_zero]
    exact defect_nonneg hz i

end Zohre.Sharp
#print axioms Zohre.Sharp.loss_eq_mean
#print axioms Zohre.Sharp.attained
#print axioms Zohre.Sharp.coeff_pos
#print axioms Zohre.Sharp.sharp_sum
#check Zohre.Sharp.sharp_sum

