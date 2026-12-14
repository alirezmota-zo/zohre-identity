import SharpDefect

/-!
Closed error bounds with no floating-point arithmetic. This file proves
optimality of both constants, a rational lower estimate, the logarithmic
bound for the infinite product and the specialization at ordinate 300.
-/
noncomputable section
namespace Zohre.Sharp
open Set Real
set_option maxHeartbeats 3000000

theorem log_lower {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (a - 1/a)/2 ≤ log a := by
  let F : ℝ → ℝ := fun x => log x - (x-1/x)/2
  let F' : ℝ → ℝ := fun x => -(x-1)^2/(2*x^2)
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt F (F' x) x := by
    have dx := hasDerivAt_id' x
    apply ((dx.log hx.ne').sub ((dx.sub ((hasDerivAt_const x (1:ℝ)).div dx hx.ne')).div_const 2)).congr_deriv
    unfold F'
    field_simp
    ring
  have m : AntitoneOn F (Ici a) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=F') (convex_Ici a)
    · exact continuousOn_of_forall_continuousAt fun x hx =>
        (d x (lt_of_lt_of_le ha hx)).continuousAt
    · exact fun x hx => (d x (lt_of_lt_of_le ha (interior_subset hx))).hasDerivWithinAt
    · intro x _
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have w := m (self_mem_Ici : a ∈ Ici a) (show (1:ℝ) ∈ Ici a from ha') ha'
  unfold F at w
  rw [log_one] at w
  norm_num at w
  simpa only [one_div] using w

theorem explicit_lower {h : ℝ} (hh : 9 ≤ h) : 20-378/h < coeff h := by
  have hp : 0 < h := by linarith
  let R := (h+1)^2*(h+16)/(h*(h+9)^2)
  have rp : 0 < R := by unfold R; positivity
  have r1 : R ≤ 1 := by
    have wr : 1-R = 16*(3*h-1)/(h*(h+9)^2) := by unfold R; field_simp; ring
    have hx : 0 < 3*h-1 := by linarith
    have : 0 < 1-R := by rw [wr]; positivity
    linarith
  let j := 24/((h+1)*(h+4))
  have cert : h^3/16 * ((R-1/R)/4+j) - (20-378/h) =
       2*(2844*h^5+72805*h^4+609658*h^3+1991637*h^2+2431620*h+979776) /
       (h*(h+1)^2*(h+4)*(h+9)^2*(h+16)) := by
    unfold R j
    field_simp
    ring
  have a : 0 < h^3/16 * ((R-1/R)/4+j) - (20-378/h) := by rw [cert]; positivity
  refine lt_of_lt_of_le (sub_pos.mp a) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (R-1/R)/4+j ≤ log R/2+j
  linarith only [log_lower rp r1]

/-- A characterization of all universal constants for the pointwise inequality.
The variables h,y,b are 4H², 4t² and 4δ², respectively. -/
theorem optimal {h A C : ℝ} (hh : 9 ≤ h) :
    (∀ y b : ℝ, h ≤ y → 0 ≤ b → b ≤ 1 →
      A * cost y b ≤ loss y b ∧ loss y b ≤ C * cost y b) ↔
    A ≤ coeff h ∧ 20 ≤ C := by
  constructor
  · intro univ
    constructor
    · obtain ⟨e,p⟩ := attained hh
      exact le_of_mul_le_mul_right ((univ h 1 le_rfl (by norm_num) le_rfl).1.trans e.le) p
    · by_contra! bad
      have cp : 0 < 20-C := by linarith
      let y := max h (378/(20-C)+1)
      have hy : h ≤ y := le_max_left _ _
      have yp : 0 < y := by linarith
      have yb : 378/(20-C) < y :=
        lt_of_lt_of_le (by linarith : 378/(20-C) < 378/(20-C)+1) (le_max_right _ _)
      have small : 378/y < 20-C := by
        apply (div_lt_iff₀ yp).mpr
        rw [mul_comm]
        exact (div_lt_iff₀ cp).mp yb
      obtain ⟨e,p⟩ := attained (hh.trans hy)
      have cc := le_of_mul_le_mul_right (e.ge.trans (univ y 1 hy (by norm_num) le_rfl).2) p
      linarith only [cc,small,explicit_lower (hh.trans hy)]
  · rintro ⟨al,cu⟩ y b hy hb hb'
    have yp : 0 < y := by linarith
    have cp : 0 ≤ cost y b := by unfold cost; positivity
    obtain ⟨x,y'⟩ := term_sharp hh hy hb hb'
    exact ⟨(mul_le_mul_of_nonneg_right al cp).trans x, y'.trans (mul_le_mul_of_nonneg_right cu cp)⟩

theorem log_bound {ι : Type*} {z : ι → ℂ} {h A b : ℝ}
    (hz : RangeData z) (hh : 9 ≤ h)
    (cut : ∀ i, Y (z i) < h → (z i).re = 1/2)
    (ha : 0 ≤ A) (hp : HasProd (fun i => 1 + 2/q (z i)) (A : ℂ))
    (hd : HasSum (fun i => (q (z i))⁻¹) (b : ℂ)) :
    coeff h * W z ≤ log (A * exp (-2*b) / P z) ∧ log (A * exp (-2*b) / P z) ≤ 20 * W z := by
  rw [(comparison hz ha hp hd).2.2]
  exact sharp_sum hz hh cut

theorem height300 {ι : Type*} {z : ι → ℂ} {A b : ℝ}
    (ht : ∀ i, 3/2 ≤ (z i).im)
    (hs : ∀ i, 0 ≤ (z i).re ∧ (z i).re ≤ 1)
    (cut : ∀ i, (z i).im < 300 → (z i).re = 1/2)
    (ha : 0 ≤ A) (hp : HasProd (fun i => 1 + 2/q (z i)) (A : ℂ))
    (hd : HasSum (fun i => (q (z i))⁻¹) (b : ℂ)) :
    19.99895 * W z ≤ log (A * exp (-2*b) / P z) ∧ log (A * exp (-2*b) / P z) ≤ 20 * W z := by
  have hz := range_of_sum ht hs hd
  have cc : ∀ i, Y (z i) < 360000 → (z i).re = 1/2 := by
    intro i hi
    unfold Y at hi
    apply cut i
    by_contra! bad
    nlinarith
  have t := log_bound hz (h:=360000) (by norm_num) cc ha hp hd
  have bnd : 19.99895 ≤ coeff 360000 := by
    exact le_trans (by norm_num : (19.99895:ℝ) ≤ 20-378/360000)
      (explicit_lower (by norm_num)).le
  have wp : 0 ≤ W z := tsum_nonneg (fun i => weight_nonneg _)
  exact ⟨(mul_le_mul_of_nonneg_right bnd wp).trans t.1,t.2⟩

end Zohre.Sharp
#print axioms Zohre.Sharp.explicit_lower
#print axioms Zohre.Sharp.optimal
#print axioms Zohre.Sharp.log_bound
#print axioms Zohre.Sharp.height300
#check Zohre.Sharp.optimal
#check Zohre.Sharp.height300

