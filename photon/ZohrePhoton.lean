import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Zohre photon identity. Comparison of two convergent products.
Lean 4.35.0 and Mathlib v4.35.0. The analytic inputs are hypotheses.
For a zero ρ, y = 4 (Im ρ)^2 and b = 4 (Re ρ - 1/2)^2.
The polynomials mm and nn are 16 times |q|² and |q+2|² respectively.
The polynomial certificates are equalities checked by ring.
-/

noncomputable section
namespace Zohre
open Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def mm (y b : ℝ) := (y + 1 - b)^2 + 4*y*b
def nn (y b : ℝ) := (y + 9 - b)^2 + 4*y*b
def ratio (y b : ℝ) := (y+1)^2 * nn y b / ((y+9)^2 * mm y b)
def adj (y b : ℝ) := 8 * (1/(y+1) - (y+1-b)/mm y b)
def cost (y b : ℝ) := 16*b/y^3
def loss (y b : ℝ) := log (ratio y b) / 2 + adj y b

theorem mm_pos {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (hb' : b ≤ 1) : 0 < mm y b := by
  have : 0 < y+1-b := by linarith
  unfold mm
  positivity

theorem nn_pos {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (hb' : b ≤ 1) : 0 < nn y b := by
  have : 0 < y+9-b := by linarith
  unfold nn
  positivity

theorem ratio_pos {y b : ℝ} (hy : 0 < y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 < ratio y b := by
  have mp := mm_pos hy hb hb'
  have np := nn_pos hy hb hb'
  unfold ratio
  positivity


private theorem lowerCert {y b : ℝ} (hy : 9 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ (1 - (ratio y b)⁻¹)/2 + adj y b - 4 * cost y b := by
  have yp : 0 < y := by linarith
  have mp := mm_pos yp hb hb'
  have np := nn_pos yp hb hb'
  have u : 0 ≤ y - 9 := sub_nonneg.mpr hy
  have p1 : 0 ≤ 1-b^1 := sub_nonneg.mpr (pow_le_one₀ hb hb')
  have p2 : 0 ≤ 1-b^2 := sub_nonneg.mpr (pow_le_one₀ hb hb')
  have p3 : 0 ≤ 1-b^3 := sub_nonneg.mpr (pow_le_one₀ hb hb')
  have p4 : 0 ≤ 1-b^4 := sub_nonneg.mpr (pow_le_one₀ hb hb')
  have e : (1 - (ratio y b)⁻¹)/2 + adj y b - 4 * cost y b =
      b * ((37765728 + 52679808 * (1 - b^1) + 4393216 * (1 - b^2) + 125728 * (1 - b^3) + 6400 * (1 - b^4)) +
       (50977184 + 27195392 * (1 - b^1) + 1852416 * (1 - b^2) + 53856 * (1 - b^3) + 1280 * (1 - b^4)) * (y - 9)^1 +
       (19209664 + 5647776 * (1 - b^1) + 302592 * (1 - b^2) + 7008 * (1 - b^3) + 64 * (1 - b^4)) * (y - 9)^2 +
       (3337280 + 591584 * (1 - b^1) + 22528 * (1 - b^2) + 288 * (1 - b^3)) * (y - 9)^3 +
       (301792 + 31328 * (1 - b^1) + 640 * (1 - b^2)) * (y - 9)^4 +
       (13856 + 672 * (1 - b^1)) * (y - 9)^5 +
       (256) * (y - 9)^6) /
      (y^3 * (y+1)^2 * nn y b * mm y b) := by
    unfold ratio adj cost
    field_simp
    unfold mm nn
    ring
  rw [e]
  positivity

private theorem upperCert {y b : ℝ} (hy : 9 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ 20 * cost y b - ((ratio y b - 1)/2 + adj y b) := by
  have yp : 0 < y := by linarith
  have mp := mm_pos yp hb hb'
  have np := nn_pos yp hb hb'
  have u : 0 ≤ y - 9 := sub_nonneg.mpr hy
  have e : 20 * cost y b - ((ratio y b - 1)/2 + adj y b) =
      b * ((1036800*b^2 + 15515712*b + 73446912) +
       (218880*b^2 + 5148000*b + 27040896) * (y - 9)^1 +
       (14720*b^2 + 610208*b + 3698240) * (y - 9)^2 +
       (320*b^2 + 30496*b + 222144) * (y - 9)^3 +
       (544*b + 4928) * (y - 9)^4) /
      (y^3 * (y+1) * (y+9)^2 * mm y b) := by
    unfold ratio adj cost
    field_simp
    unfold mm nn
    ring
  rw [e]
  positivity

private theorem enhancedCert {y b : ℝ} (hy : 144 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ (1 - (ratio y b)⁻¹)/2 + adj y b - 17 * cost y b := by
  have yp : 0 < y := by linarith
  have mp := mm_pos yp hb hb'
  have np := nn_pos yp hb hb'
  have u : 0 ≤ y - 144 := sub_nonneg.mpr hy
  have p1 : 0 ≤ 1-b^1 := sub_nonneg.mpr (pow_le_one₀ hb hb')
  have p2 : 0 ≤ 1-b^2 := sub_nonneg.mpr (pow_le_one₀ hb hb')
  have p3 : 0 ≤ 1-b^3 := sub_nonneg.mpr (pow_le_one₀ hb hb')
  have p4 : 0 ≤ 1-b^4 := sub_nonneg.mpr (pow_le_one₀ hb hb')
  have e : (1 - (ratio y b)⁻¹)/2 + adj y b - 17 * cost y b =
      b * ((72783209299968 + 96204516136128 * (1 - b^1) + 805790209376 * (1 - b^2) + 3275204288 * (1 - b^3) + 5718800 * (1 - b^4)) +
       (5657496408064 + 3318284022592 * (1 - b^1) + 22421425536 * (1 - b^2) + 68723136 * (1 - b^3) + 78880 * (1 - b^4)) * (y - 144)^1 +
       (142669086464 + 45784887168 * (1 - b^1) + 233980224 * (1 - b^2) + 480576 * (1 - b^3) + 272 * (1 - b^4)) * (y - 144)^2 +
       (1722343552 + 315887136 * (1 - b^1) + 1085312 * (1 - b^2) + 1120 * (1 - b^3)) * (y - 144)^3 +
       (11008368 + 1089792 * (1 - b^1) + 1888 * (1 - b^2)) * (y - 144)^4 +
       (36096 + 1504 * (1 - b^1)) * (y - 144)^5 +
       (48) * (y - 144)^6) /
      (y^3 * (y+1)^2 * nn y b * mm y b) := by
    unfold ratio adj cost
    field_simp
    unfold mm nn
    ring
  rw [e]
  positivity

theorem pointwise {y b : ℝ} (hy : 9 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    4 * cost y b ≤ loss y b ∧ loss y b ≤ 20 * cost y b := by
  have rp := ratio_pos (by linarith : 0 < y) hb hb'
  unfold loss
  constructor
  · linarith only [lowerCert hy hb hb', one_sub_inv_le_log_of_pos rp]
  · linarith only [upperCert hy hb hb', log_le_sub_one_of_pos rp]

theorem enhanced {y b : ℝ} (hy : 144 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    17 * cost y b ≤ loss y b := by
  have rp := ratio_pos (by linarith : 0 < y) hb hb'
  unfold loss
  linarith only [enhancedCert hy hb hb', one_sub_inv_le_log_of_pos rp]

/-- Unscaled complex zero, grouped with its functional-equation partner. -/
def q (z : ℂ) := z*(1-z)
def Y (z : ℂ) := 4*z.im^2
def B (z : ℂ) := 4*(z.re-1/2)^2
def X (z : ℂ) := 8/(1+Y z)
def projected (z : ℂ) := (1 + X z) * exp (-X z)
def weight (z : ℂ) := (z.re-1/2)^2 / z.im^6
def defect (z : ℂ) := loss (Y z) (B z)

theorem weight_eq (z : ℂ) : weight z = cost (Y z) (B z) := by
  unfold weight cost Y B
  ring

theorem B_nonneg (z : ℂ) : 0 ≤ B z := by unfold B; positivity

theorem square_m (z : ℂ) : Complex.normSq (q z) = mm (Y z) (B z) / 16 := by
  simp only [q, mm, Y, B, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

theorem square_n (z : ℂ) : Complex.normSq (q z + 2) = nn (Y z) (B z) / 16 := by
  simp [q, nn, Y, B, Complex.normSq_apply]
  ring

theorem adjusted_re (z : ℂ) :
    adj (Y z) (B z) = X z - 2*((q z)⁻¹).re := by
  have h : (q z).re = (Y z + 1 - B z)/4 := by
    simp [q,Y,B]
    ring
  rw [Complex.inv_re, h, square_m]
  unfold adj X
  ring

theorem square_ratio {z : ℂ} (hy : 0 < Y z) (hb : B z ≤ 1) :
    ratio (Y z) (B z) = (‖1 + 2/q z‖ / (1 + X z))^2 := by
  have mp := mm_pos hy (B_nonneg z) hb
  have nz : q z ≠ 0 := Complex.normSq_pos.mp (by rw [square_m]; positivity)
  have eq : 1 + 2/q z = (q z + 2)/q z := by rw [add_div, div_self nz]
  rw [eq, div_pow, Complex.sq_norm, Complex.normSq_div, square_n, square_m]
  unfold ratio X
  have hp : 0 < 1 + Y z := by positivity
  have he : 1 + 8 / (1 + Y z) = (Y z+9)/(Y z+1) := by
    rw [add_comm 1 (Y z)]
    field_simp
    ring
  rw [he]
  field_simp

theorem split_factor {z : ℂ} (hy : 0 < Y z) (hb : B z ≤ 1) :
    ‖1 + 2 / q z‖ * exp (-2 * ((q z)⁻¹).re) = projected z * exp (defect z) := by
  have hx : 0 < 1 + X z := by unfold X; positivity
  have hr : 0 < ‖1 + 2 / q z‖ / (1 + X z) := by
    have hn := ratio_pos hy (B_nonneg z) hb
    rw [square_ratio hy hb] at hn
    exact lt_of_le_of_ne (by positivity) (by intro he; rw [← he] at hn; norm_num at hn)
  have hlog : log (ratio (Y z) (B z)) / 2 = log (‖1 + 2/q z‖ / (1+X z)) := by
    rw [square_ratio hy hb, Real.log_pow]
    norm_num
  unfold projected defect loss
  rw [hlog, adjusted_re, Real.exp_add, Real.exp_log hr]
  calc
    _ = ‖1 + 2 / q z‖ * (exp (-X z) * exp (X z - 2 * ((q z)⁻¹).re)) := by
      rw [← Real.exp_add, show -X z + (X z - 2 * ((q z)⁻¹).re) = -2 * ((q z)⁻¹).re by ring]
    _ = _ := by field_simp

variable {ι : Type*} (z : ι → ℂ)

/-- Only geometry and convergence, with no critical-line premise. -/
structure RangeData : Prop where
  large : ∀ i, 9 ≤ Y (z i)
  strip : ∀ i, B (z i) ≤ 1
  finiteMass : Summable (fun i => 1 / Y (z i))

variable {z} (h : RangeData z)

theorem weight_nonneg (w : ℂ) : 0 ≤ weight w := by unfold weight; positivity

include h
theorem ypos (i : ι) : 0 < Y (z i) := by linarith [h.large i]

theorem term_bounds (i : ι) :
    4 * weight (z i) ≤ defect (z i) ∧ defect (z i) ≤ 20 * weight (z i) := by
  rw [weight_eq]
  exact pointwise (h.large i) (B_nonneg _) (h.strip i)

theorem weights_sum : Summable (fun i => weight (z i)) := by
  refine Summable.of_nonneg_of_le (fun i => weight_nonneg _) ?_ (h.finiteMass.mul_left 16)
  intro i
  rw [weight_eq]
  have yp := ypos h i
  have hy : 1 ≤ Y (z i) := by linarith [h.large i]
  have hc : Y (z i) ≤ Y (z i)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ Y (z i)*(Y (z i)+1) by positivity)]
  unfold cost
  calc
    _ ≤ 16 * 1 / Y (z i)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.strip i) (by norm_num)) (by positivity)
    _ ≤ 16 * 1 / Y (z i) := div_le_div_of_nonneg_left (by norm_num) yp hc
    _ = _ := by ring

theorem defect_nonneg (i : ι) : 0 ≤ defect (z i) :=
  le_trans (mul_nonneg (by norm_num) (weight_nonneg _)) (term_bounds h i).1

theorem defects_sum : Summable (fun i => defect (z i)) :=
  Summable.of_nonneg_of_le (defect_nonneg h) (fun i => (term_bounds h i).2)
    ((weights_sum h).mul_left 20)

def W (a : ι → ℂ) := ∑' i, weight (a i)
def L (a : ι → ℂ) := ∑' i, defect (a i)
def P (a : ι → ℂ) := ∏' i, projected (a i)

theorem bounds : 4 * W z ≤ L z ∧ L z ≤ 20 * W z := by
  unfold W L
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ⟨((weights_sum h).mul_left 4).tsum_le_tsum (fun i => (term_bounds h i).1) (defects_sum h),
    (defects_sum h).tsum_le_tsum (fun i => (term_bounds h i).2) ((weights_sum h).mul_left 20)⟩

theorem strong_bounds (high : ∀ i, 144 ≤ Y (z i)) : 17 * W z ≤ L z ∧ L z ≤ 20 * W z := by
  refine ⟨?_,(bounds h).2⟩
  unfold W L
  rw [← tsum_mul_left]
  refine ((weights_sum h).mul_left 17).tsum_le_tsum ?_ (defects_sum h)
  intro i
  rw [weight_eq]
  exact enhanced (high i) (B_nonneg _) (h.strip i)

theorem zero_iff : L z = 0 ↔ ∀ i, (z i).re = 1/2 := by
  constructor
  · intro hl i
    by_contra he
    have pp : 0 < cost (Y (z i)) (B (z i)) := by
      have bpos : 0 < B (z i) := mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
      have := ypos h i
      unfold cost
      positivity
    rw [← weight_eq] at pp
    have lower := (term_bounds h i).1
    have hh : 0 < L z := (defects_sum h).tsum_pos (defect_nonneg h) i (by linarith)
    exact hh.ne' hl
  · intro he
    have hz : W z = 0 := by simp [W, weight, he]
    exact le_antisymm (by linarith [(bounds h).2]) (by linarith [(bounds h).1])

theorem x_sum : Summable (fun i => X (z i)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (h.finiteMass.mul_left 8)
  · intro i
    have := ypos h i
    unfold X
    positivity
  · intro i
    unfold X
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (ypos h i) (by linarith)

theorem projected_convergence :
    HasProd (fun i => projected (z i)) (P z) ∧ 0 < P z := by
  have hx := x_sum h
  have hp : ∀ i, 0 < projected (z i) := by
    intro i
    have := ypos h i
    unfold projected X
    positivity
  have ls : Summable (fun i => log (projected (z i))) := by
    refine ((Real.summable_log_one_add_of_summable hx).sub hx).congr ?_
    intro i
    have := ypos h i
    have xp : 0 < 1 + X (z i) := by unfold X; positivity
    unfold projected
    rw [Real.log_mul xp.ne' (Real.exp_ne_zero _), Real.log_exp, sub_eq_add_neg]
  have hq := Real.hasProd_of_hasSum_log hp ls.hasSum
  unfold P
  rw [hq.tprod_eq]
  exact ⟨hq, Real.exp_pos _⟩

/-- The two classical analytic inputs at 2 and 1 imply the precise gap identity. -/
theorem product_formula {A b : ℝ} (ha : 0 ≤ A)
    (hprod : HasProd (fun i => 1 + 2/q (z i)) (A : ℂ))
    (hsum : HasSum (fun i => (q (z i))⁻¹) (b : ℂ)) :
    A * exp (-2 * b) = P z * exp (L z) := by
  have full := hprod.norm.mul ((Complex.hasSum_re hsum).mul_left (-2)).rexp
  rw [Complex.norm_of_nonneg ha, Complex.ofReal_re] at full
  have other := (projected_convergence h).1.mul (defects_sum h).hasSum.rexp
  have e : (fun i => ‖1 + 2/q (z i)‖ * exp (-2 * ((q (z i))⁻¹).re)) =
        (fun i => projected (z i) * exp (defect (z i))) :=
    funext fun i => split_factor (ypos h i) (h.strip i)
  change HasProd (fun i => ‖1 + 2/q (z i)‖ * exp (-2 * ((q (z i))⁻¹).re)) _ at full
  rw [e] at full
  exact full.unique other

theorem comparison {A b : ℝ} (ha : 0 ≤ A)
    (hprod : HasProd (fun i => 1 + 2/q (z i)) (A : ℂ))
    (hsum : HasSum (fun i => (q (z i))⁻¹) (b : ℂ)) :
    P z ≤ A * exp (-2 * b) ∧
    (A * exp (-2 * b) = P z ↔ ∀ i, (z i).re = 1/2) ∧
    log (A * exp (-2 * b) / P z) = L z := by
  rw [product_formula h ha hprod hsum]
  have hp := (projected_convergence h).2
  have hl : 0 ≤ L z := tsum_nonneg (defect_nonneg h)
  constructor
  · simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) hp.le
  constructor
  · rw [← zero_iff h, ← Real.exp_eq_one_iff]
    exact ⟨fun e => mul_left_cancel₀ hp.ne' (e.trans (mul_one _).symm),
      fun e => by rw [e, mul_one]⟩
  · rw [mul_div_cancel_left₀ _ hp.ne', Real.log_exp]

end Zohre

namespace Zohre
open Real
def Raw {ι : Type*} (z : ι → ℂ) := ∏' i, (1 + X (z i))
def U {ι : Type*} (z : ι → ℂ) := ∑' i, X (z i)

private theorem ratio_aux {y b : ℝ} (hy : 9 ≤ y) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ratio y b ≤ 1 ∧ (0 < b → ratio y b < 1) := by
  have yp : 0 < y := by linarith
  have mp := mm_pos yp hb hb'
  have e : 1 - ratio y b =
      16*b*(3*y^2+y*b+10*y+5*b-9) / ((y+9)^2 * mm y b) := by
    unfold ratio
    field_simp
    unfold nn mm
    ring
  have vp : 0 < 3*y^2+y*b+10*y+5*b-9 := by nlinarith
  constructor
  · apply sub_nonneg.mp
    rw [e]
    positivity
  · intro h
    apply sub_pos.mp
    rw [e]
    positivity

variable {ι : Type*} {z : ι → ℂ} (h : RangeData z)
include h
theorem factorize : P z = Raw z * exp (-U z) := by
  have hr := Real.multipliable_one_add_of_summable (x_sum h)
  have he := hr.hasProd.mul (x_sum h).hasSum.neg.rexp
  exact (projected_convergence h).1.unique he

theorem two_tests {A b : ℝ} (ha : 0 < A)
    (hprod : HasProd (fun i => 1 + 2/q (z i)) (A : ℂ))
    (hsum : HasSum (fun i => (q (z i))⁻¹) (b : ℂ)) :
    A ≤ Raw z ∧ 2*b ≤ U z ∧ (A = Raw z ↔ ∀ i, (z i).re = 1/2) ∧
      (2*b = U z ↔ ∀ i, (z i).re = 1/2) := by
  have hs := (Complex.hasSum_re hsum).mul_left 2
  rw [Complex.ofReal_re] at hs
  have xa := (x_sum h).hasSum
  have hd : HasSum (fun i => adj (Y (z i)) (B (z i))) (U z - 2*b) := by
    simp_rw [adjusted_re]
    exact xa.sub hs
  have le : ∀ i, defect (z i) ≤ adj (Y (z i)) (B (z i)) := by
    intro i
    have hlog := log_le_sub_one_of_pos (ratio_pos (ypos h i) (B_nonneg _) (h.strip i))
    unfold defect loss
    linarith only [hlog, (ratio_aux (h.large i) (B_nonneg _) (h.strip i)).1]
  have sumle : L z ≤ U z - 2*b := hasSum_le le (defects_sum h).hasSum hd
  have strict : L z = U z - 2*b ↔ ∀ i, (z i).re = 1/2 := by
    constructor
    · intro ee i
      by_contra off
      have bp : 0 < B (z i) := mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr off))
      have low : defect (z i) < adj (Y (z i)) (B (z i)) := by
        have hlog := log_le_sub_one_of_pos (ratio_pos (ypos h i) bp.le (h.strip i))
        unfold defect loss
        linarith only [hlog, (ratio_aux (h.large i) bp.le (h.strip i)).2 bp]
      exact (hasSum_lt (i := i) le low (defects_sum h).hasSum hd).ne ee
    · intro onL
      rw [(zero_iff h).mpr onL]
      have ha0 : (fun i => adj (Y (z i)) (B (z i))) = fun _ => (0:ℝ) := by
        funext i
        have bz : B (z i) = 0 := by simp [B,onL i]
        rw [bz]
        unfold adj mm
        have yp := ypos h i
        simp only [sub_zero, mul_zero, add_zero]
        field_simp
        ring
      rw [ha0] at hd
      exact hasSum_zero.unique hd
  have pos : 0 ≤ L z := tsum_nonneg (defect_nonneg h)
  have ident : Raw z = A * exp (U z - 2*b - L z) := by
    have c := product_formula h ha.le hprod hsum
    rw [factorize h] at c
    apply mul_right_cancel₀ (Real.exp_ne_zero (-U z + L z))
    rw [mul_assoc, ← exp_add, show U z - 2*b - L z + (-U z + L z) = -2*b by ring, c,
      mul_assoc, ← exp_add]
  refine ⟨?_, by linarith, ?_, ?_⟩
  · rw [ident]
    simpa using mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_nonneg.mpr sumle)) ha.le
  · rw [ident, ← strict]
    constructor
    · intro he
      have e : exp (U z - 2*b - L z) = 1 :=
        mul_left_cancel₀ ha.ne' (he.symm.trans (mul_one _).symm)
      linarith [(exp_eq_one_iff _).mp e]
    · intro he
      rw [he, sub_self, exp_zero, mul_one]
  · constructor
    · intro he
      exact (zero_iff h).mp (by linarith)
    · intro onL
      linarith [(zero_iff h).mpr onL, strict.mpr onL]

end Zohre

/-! The square lattice with the origin omitted. u = r^2 and r = T*/T.
The real parameter k allows any term -k r in the scaled logarithm.
The physical entropy and heat capacity are defined by actual derivatives.
-/
namespace Zohre
open Real
open scoped Topology
abbrev Node := {p : ℤ × ℤ // 0 < (p.1 : ℝ)^2 + (p.2 : ℝ)^2}

def a (p : Node) : ℝ := (p.val.1 : ℝ)^2
def j (p : Node) : ℝ := (p.val.2 : ℝ)^2
def flip : Node ≃ Node where
  toFun p := ⟨(p.val.2, p.val.1), by simpa [add_comm] using p.property⟩
  invFun p := ⟨(p.val.2, p.val.1), by simpa [add_comm] using p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def base (p : Node) : ℝ := a p + j p
def d (p : Node) (u : ℝ) := a p + j p * u
def rad (p : Node) : ℝ := 1 / base p ^ 2
def ang (p : Node) : ℝ := (a p ^ 2 - 6 * a p * j p + j p ^ 2) / base p ^ 4
def f (p : Node) (u : ℝ) := 1 / (d p u)^2
def f₁ (p : Node) (u : ℝ) := (-2 * j p) / (d p u)^3
def f₂ (p : Node) (u : ℝ) := (6 * j p ^ 2) / (d p u)^4

def series0 (u : ℝ) := ∑' p, f p u
def series1 (u : ℝ) := ∑' p, f₁ p u
def series2 (u : ℝ) := ∑' p, f₂ p u

def logZ (k r : ℝ) := r * series0 (r^2) / (2 * π^2) - k*r
def entropy (k r : ℝ) := logZ k r - r * deriv (logZ k) r
def heat (k r : ℝ) := -r * deriv (entropy k) r
def quantity (k : ℝ) := 30 * entropy k 1 * (2*heat k 1 - 3*entropy k 1) / π^2

lemma bp (p : Node) : 0 < base p := p.property
lemma ap (p : Node) : 0 ≤ a p := by unfold a; positivity
lemma jp (p : Node) : 0 ≤ j p := by unfold j; positivity

lemma d_bound (p : Node) {u : ℝ} (hu : 1/2 < u) : base p / 2 ≤ d p u := by
  unfold base d
  nlinarith [ap p, mul_nonneg (jp p) (sub_nonneg.mpr hu.le)]

lemma dpos (p : Node) {u : ℝ} (hu : 1/2 < u) : 0 < d p u :=
  lt_of_lt_of_le (half_pos (bp p)) (d_bound p hu)

lemma d_deriv (p : Node) (u : ℝ) : HasDerivAt (d p) (j p) u := by
  exact (((hasDerivAt_id' u).const_mul (j p)).const_add (a p)).congr_deriv (mul_one _)

lemma deriv0 (p : Node) (u : ℝ) (hu : 1/2 < u) : HasDerivAt (f p) (f₁ p u) u := by
  have dp := dpos p hu
  have H := (hasDerivAt_const u (1:ℝ)).div ((d_deriv p u).pow 2)
    (show (d p ^ 2) u ≠ 0 by change (d p u)^2 ≠ 0; positivity)
  refine H.congr_deriv ?_
  unfold f₁
  simp only [Pi.pow_apply]
  norm_num
  field_simp


lemma deriv1 (p : Node) (u : ℝ) (hu : 1/2 < u) : HasDerivAt (f₁ p) (f₂ p u) u := by
  have dp := dpos p hu
  have H := (hasDerivAt_const u (-2 * j p)).div ((d_deriv p u).pow 3)
    (show (d p ^ 3) u ≠ 0 by change (d p u)^3 ≠ 0; positivity)
  refine H.congr_deriv ?_
  unfold f₂
  simp only [Pi.pow_apply]
  norm_num
  field_simp
  ring

lemma bound1 (p : Node) (u : ℝ) (hu : 1/2 < u) : ‖f₁ p u‖ ≤ 16 * rad p := by
  have pos := bp p
  have dj := jp p
  have dh := dpos p hu
  have jb : j p ≤ base p := le_add_of_nonneg_left (ap p)
  have neg : f₁ p u ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) dj) (by positivity)
  rw [Real.norm_of_nonpos neg]
  unfold f₁ rad
  rw [← neg_div, ← neg_mul, neg_neg]
  calc
    _ ≤ 2 * base p / (base p/2)^3 := div_le_div₀ (by positivity)
      (by linarith) (by positivity) (pow_le_pow_left₀ (by positivity) (d_bound p hu) 3)
    _ = _ := by field_simp; ring

lemma bound2 (p : Node) (u : ℝ) (hu : 1/2 < u) : ‖f₂ p u‖ ≤ 96 * rad p := by
  have pos := bp p
  have dj := jp p
  have dh := dpos p hu
  have jb : j p ≤ base p := le_add_of_nonneg_left (ap p)
  unfold f₂ rad
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 6 * (base p)^2 / (base p/2)^4 := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dj jb 2) (by norm_num))
      (by positivity) (pow_le_pow_left₀ (by positivity) (d_bound p hu) 4)
    _ = _ := by field_simp; ring

lemma series1_sum (hs : Summable rad) : Summable (fun p => f₁ p 1) :=
  (hs.mul_left 16).of_norm_bounded (fun p => bound1 p 1 (by norm_num))

lemma series2_sum (hs : Summable rad) : Summable (fun p => f₂ p 1) :=
  (hs.mul_left 96).of_norm_bounded (fun p => bound2 p 1 (by norm_num))

lemma series0_deriv (hs : Summable rad) {u : ℝ} (hu : 1/2 < u) :
    HasDerivAt series0 (series1 u) u := by
  have h0 : Summable (fun p => f p 1) := hs.congr (fun p => by simp [f,d,rad,base])
  exact hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f₁) (hs.mul_left 16)
    isOpen_Ioi isPreconnected_Ioi deriv0 bound1 (show 1/2 < (1:ℝ) by norm_num) h0 hu

lemma series1_deriv (hs : Summable rad) {u : ℝ} (hu : 1/2 < u) :
    HasDerivAt series1 (series2 u) u :=
  hasDerivAt_tsum_of_isPreconnected (g := f₁) (g' := f₂) (hs.mul_left 96)
    isOpen_Ioi isPreconnected_Ioi deriv1 bound2 (show 1/2 < (1:ℝ) by norm_num) (series1_sum hs) hu

lemma s_eq (hs : Summable rad) (k r : ℝ) (hr : 1/2 < r^2) :
    entropy k r = -(r^3 * series1 (r^2) / π^2) := by
  have hder := series0_deriv hs hr
  have hd := ((((hasDerivAt_id' r).mul (hder.comp (h := fun x : ℝ => x^2) r ((hasDerivAt_id' r).pow 2))).div_const
    (2 * π^2)).sub ((hasDerivAt_id' r).const_mul k)).deriv
  simp only [Pi.mul_def, Pi.sub_def, Function.comp_def] at hd
  unfold entropy
  change logZ k r - r * deriv (fun t => t * series0 (t^2) / (2*π^2) - k*t) r = _
  rw [hd]
  unfold logZ
  norm_num
  ring

lemma v_eq (hs : Summable rad) (k : ℝ) :
    heat k 1 = (3 * series1 1 + 2 * series2 1) / π^2 := by
  have hr : 1/2 < (1:ℝ)^2 := by norm_num
  have he : entropy k =ᶠ[𝓝 (1:ℝ)] (fun r => -(r^3 * series1 (r^2) / π^2)) := by
    filter_upwards [lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)] with r h
    exact s_eq hs k r (by nlinarith)
  have hd := (((((hasDerivAt_id' (1:ℝ)).pow 3).mul ((series1_deriv hs hr).comp (h := fun x : ℝ => x^2) 1
    ((hasDerivAt_id' (1:ℝ)).pow 2))).div_const (π^2)).neg).deriv
  simp only [Pi.mul_def, Pi.neg_def, Function.comp_def, Pi.pow_def] at hd
  unfold heat
  rw [he.deriv_eq]
  rw [hd]
  norm_num
  ring

lemma pair1 (p : Node) : f₁ p 1 + f₁ (flip p) 1 = -2 * rad p := by
  have hp : 0 < a p + j p := bp p
  unfold f₁ d rad base
  rw [show j (flip p) = a p by rfl, show a (flip p) = j p by rfl, mul_one, mul_one, add_comm (j p)]
  field_simp
  ring

lemma pair2 (p : Node) :
    f₂ p 1 + f₂ (flip p) 1 = 9/2 * rad p + 3/2 * ang p := by
  have hp : 0 < a p + j p := bp p
  unfold f₂ d rad base ang
  unfold base
  rw [show j (flip p) = a p by rfl, show a (flip p) = j p by rfl, mul_one, mul_one, add_comm (j p)]
  field_simp
  ring

theorem matched_values {R A : ℝ} (hr : HasSum rad R) (ha : HasSum ang A) (k : ℝ) :
    entropy k 1 = R / π^2 ∧ 2*heat k 1 - 3*entropy k 1 = 3*A / π^2 := by
  have hs := hr.summable
  have hs1 : HasSum (fun p => f₁ p 1) (series1 1) := (series1_sum hs).hasSum
  have hs2 : HasSum (fun p => f₂ p 1) (series2 1) := (series2_sum hs).hasSum
  have p1 := hs1.add (flip.hasSum_iff.mpr hs1)
  have p2 := hs2.add (flip.hasSum_iff.mpr hs2)
  simp only [Function.comp_apply, pair1] at p1
  simp only [Function.comp_apply, pair2] at p2
  have ec := p1.unique (hr.mul_left (-2))
  have ev := p2.unique ((hr.mul_left (9/2)).add (ha.mul_left (3/2)))
  have e1 : series1 1 = -R := by linarith
  have e2 : series2 1 = 9/4*R + 3/4*A := by linarith
  rw [v_eq hs k, s_eq hs k 1 (by norm_num), one_pow, one_pow, e1, e2]
  constructor <;> ring

theorem field_equality {G θ : ℝ} (hr : HasSum rad (2*π^2*G/3))
    (ha : HasSum ang (π^4*θ^8/60)) (k : ℝ) : quantity k = G * θ^8 := by
  obtain ⟨hs,hc⟩ := matched_values hr ha k
  unfold quantity
  rw [hc, hs]
  have := Real.pi_pos
  field_simp
  ring

theorem slope_normalisation {γ b θ : ℝ} (ht : 0 < θ)
    (hb : b = γ/2 + log (4/π)/2 - 4*log θ) :
    exp γ * exp (-2*b) = π*θ^8/4 := by
  have hp := Real.pi_pos
  rw [← exp_add, show γ + -2*b = (8:ℕ)*log θ - log (4/π) by rw [hb]; norm_num; ring,
    Real.exp_sub, Real.exp_nat_mul, Real.exp_log ht, Real.exp_log (by positivity)]
  field_simp

end Zohre

namespace Zohre
open Real
variable {κ : Type*} {z : κ → ℂ}

theorem range_of_sum {b : ℝ} (ht : ∀ i, 3/2 ≤ (z i).im)
    (hs : ∀ i, 0 ≤ (z i).re ∧ (z i).re ≤ 1)
    (hsum : HasSum (fun i => (q (z i))⁻¹) (b : ℂ)) : RangeData z := by
  have yl : ∀ i, 9 ≤ Y (z i) := by
    intro i
    unfold Y
    nlinarith [ht i]
  have bl : ∀ i, B (z i) ≤ 1 := by
    intro i
    unfold B
    nlinarith [(hs i).1,(hs i).2]
  refine ⟨yl, bl, Summable.of_nonneg_of_le ?_ ?_ (Complex.hasSum_re hsum).summable⟩
  · intro i
    have yp : 0 < Y (z i) := by linarith [yl i]
    positivity
  intro i
  have yp : 0 < Y (z i) := by linarith [yl i]
  have b0 := B_nonneg (z i)
  have b1 := bl i
  have mp := mm_pos yp b0 b1
  have e : (q (z i)).re = (Y (z i) + 1 - B (z i))/4 := by
    simp [q,Y,B]
    ring
  rw [Complex.inv_re, square_m, e]
  field_simp
  unfold mm
  have yb := mul_le_mul_of_nonneg_left b1 yp.le
  have hyb := mul_nonneg yp.le b0
  nlinarith [yl i, pow_le_one₀ (n:=2) b0 b1]

/-- Inputs are the strip and low-height bound, two ordinary square sums,
the completed beta value and logarithmic derivative as a product and sum,
and the evaluation of the latter. The critical line is NOT a hypothesis. -/
theorem photon_identity {G θ γ b : ℝ} (k : ℝ) (hg : 0 < G) (hθ : 0 < θ)
    (hr : HasSum rad (2*π^2*G/3)) (ha : HasSum ang (π^4*θ^8/60))
    (ht : ∀ i, 3/2 ≤ (z i).im) (hs : ∀ i, 0 ≤ (z i).re ∧ (z i).re ≤ 1)
    (hv : HasProd (fun i => 1 + 2/q (z i)) (↑(4*G/π) : ℂ))
    (hd : HasSum (fun i => (q (z i))⁻¹) (b : ℂ))
    (hb : b = γ/2 + log (4/π)/2 - 4*log θ) :
    quantity k = G*θ^8 ∧
    quantity k = exp γ * P z * exp (L z) ∧
    (quantity k = exp γ * P z ↔ ∀ i, (z i).re = 1/2) ∧
    (4*W z ≤ L z ∧ L z ≤ 20*W z) ∧
    (4*G/π = Raw z ↔ ∀ i, (z i).re = 1/2) ∧
    (2*b = U z ↔ ∀ i, (z i).re = 1/2) := by
  have h := range_of_sum ht hs hd
  have hp := Real.pi_pos
  have hA : 0 < 4*G/π := by positivity
  have he : quantity k = exp γ * (4*G/π * exp (-2*b)) := by
    rw [field_equality hr ha k, mul_left_comm (exp γ), slope_normalisation hθ hb]
    field_simp
  have tests := two_tests h hA hv hd
  refine ⟨field_equality hr ha k, ?_, ?_, bounds h, tests.2.2.1, tests.2.2.2⟩
  · rw [he, product_formula h hA.le hv hd, mul_assoc]
  · rw [he, mul_right_inj' (Real.exp_ne_zero γ)]
    exact (comparison h hA.le hv hd).2.1

/-- The two separate optical readings, before taking their product. -/
theorem readings {G θ γ b : ℝ} (k : ℝ) (hg : 0 < G) (hθ : 0 < θ)
    (hr : HasSum rad (2*π^2*G/3)) (ha : HasSum ang (π^4*θ^8/60))
    (ht : ∀ i, 3/2 ≤ (z i).im) (hs : ∀ i, 0 ≤ (z i).re ∧ (z i).re ≤ 1)
    (hv : HasProd (fun i => 1 + 2/q (z i)) (↑(4*G/π) : ℂ))
    (hd : HasSum (fun i => (q (z i))⁻¹) (b : ℂ))
    (hb : b = γ/2 + log (4/π)/2 - 4*log θ) :
    6*entropy k 1/π ≤ Raw z ∧
    exp (γ - U z) ≤ 5*(2*heat k 1-3*entropy k 1)/π ∧
    (6*entropy k 1/π = Raw z ↔ ∀ i, (z i).re = 1/2) ∧
    (5*(2*heat k 1-3*entropy k 1)/π = exp (γ - U z) ↔ ∀ i, (z i).re = 1/2) := by
  have hp := Real.pi_pos
  have hA : 0 < 4*G/π := by positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := two_tests (range_of_sum ht hs hd) hA hv hd
  obtain ⟨sv,cv⟩ := matched_values hr ha k
  have e : 6*entropy k 1/π = 4*G/π := by rw [sv]; field_simp; norm_num
  have c : 5*(2*heat k 1-3*entropy k 1)/π = exp (γ - 2*b) := by
    rw [cv, sub_eq_add_neg, ← neg_mul, Real.exp_add, slope_normalisation hθ hb]
    field_simp
    norm_num
  rw [e,c, Real.exp_le_exp, Real.exp_injective.eq_iff, sub_right_inj]
  exact ⟨h₁,by linarith,h₃,h₄⟩

end Zohre

#print axioms Zohre.pointwise
#print axioms Zohre.strong_bounds
#print axioms Zohre.comparison
#print axioms Zohre.two_tests
#print axioms Zohre.field_equality
#print axioms Zohre.photon_identity
#print axioms Zohre.readings
#check Zohre.photon_identity
#check Zohre.readings
