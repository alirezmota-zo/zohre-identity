import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The convex mass bound for the two-ordinate argument. -/
set_option autoImplicit false
noncomputable section
namespace TwoOrdinates

variable {b Y : ℝ} {φ : ℝ → ℝ}

theorem chord (h : ConvexOn ℝ (Set.Icc 0 b) φ) (hz : φ 0 = 0)
    {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr : 0 < r) (hb : r ≤ b) :
    φ x ≤ φ r / r * x := by
  have hc := h.2 (show r ∈ Set.Icc 0 b from ⟨hr.le,hb⟩)
    (show (0:ℝ) ∈ Set.Icc 0 b from ⟨le_rfl,hr.le.trans hb⟩)
    (div_nonneg hx hr.le) (sub_nonneg.mpr ((div_le_one hr).mpr hxr))
    (show x/r + (1-x/r) = 1 by ring)
  simp only [smul_eq_mul, hz, mul_zero, add_zero, div_mul_cancel₀ _ hr.ne'] at hc
  exact hc.trans_eq (by ring)

theorem two_terms (h : ConvexOn ℝ (Set.Icc 0 b) φ)
    {x r : ℝ} (hr : 0 ≤ r) (hb : r < b) (hx : r ≤ x) (hx' : x ≤ b) :
    φ x + φ (b+r-x) ≤ φ b + φ r := by
  let a := (x-r)/(b-r)
  have hh : 0 < b-r := sub_pos.mpr hb
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx) hh.le
  have hd : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hh).mpr (by linarith))
  have u : b ∈ Set.Icc (0:ℝ) b := ⟨hr.trans hb.le,le_rfl⟩
  have v : r ∈ Set.Icc (0:ℝ) b := ⟨hr,hb.le⟩
  have he : a * (b-r) = x-r := div_mul_cancel₀ _ hh.ne'
  have hf := h.2 u v ha hd (by ring)
  have hg := h.2 v u ha hd (by ring)
  simp only [smul_eq_mul] at hf hg
  rw [show a*b+(1-a)*r=x by linarith] at hf
  rw [show a*r+(1-a)*b=b+r-x by linarith] at hg
  linarith

variable {ι : Type*} {y : ι → ℝ}

theorem sum_slope (hs : HasSum y Y) (hy : ∀ i, 0 ≤ y i)
    (h : ConvexOn ℝ (Set.Icc 0 b) φ) (hz : φ 0 = 0)
    {r P : ℝ} (hr : 0 < r) (hb : r ≤ b) (hr' : ∀ i, y i ≤ r)
    (hp : HasSum (fun i => φ (y i)) P) : P ≤ φ r / r * Y :=
  hasSum_le (fun i => chord h hz (hy i) (hr' i) hr hb) hp (hs.mul_left _)

theorem cap_sum (hs : HasSum y Y) (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, y i ≤ b)
    (hl : b < Y) (hh : Y < 2*b) (h : ConvexOn ℝ (Set.Icc 0 b) φ)
    (hz : φ 0 = 0) {P : ℝ} (hp : HasSum (fun i => φ (y i)) P) :
    P ≤ φ b + φ (Y-b) := by
  classical
  have hb : 0 < b := by linarith
  have hr : 0 < Y-b := sub_pos.mpr hl
  have hr' : Y-b < b := by linarith
  by_cases hd : ∀ i, y i ≤ Y-b
  · have ha := sum_slope hs hy h hz hr hr'.le hd hp
    have he := chord h hz hr.le hr'.le hb le_rfl
    have ht : φ (Y-b)/(Y-b)*b ≤ φ b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      rw [div_mul_eq_mul_div, le_div_iff₀ hb] at he
      exact he
    have hi : φ (Y-b)/(Y-b)*(Y-b) = φ (Y-b) := div_mul_cancel₀ _ hr.ne'
    linarith
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  let z := fun j => y j - if j = i then y i else 0
  have hsz : HasSum z (Y-y i) := hs.sub (hasSum_ite_eq i (y i))
  have hz0 : ∀ j, 0 ≤ z j := by
    intro j
    by_cases e : j = i
    · simp [z,e]
    · simpa [z,e] using hy j
  have hpz : HasSum (fun j => φ (z j)) (P - φ (y i)) := by
    convert hp.sub (hasSum_ite_eq i (φ (y i))) using 1
    funext j
    by_cases e : j = i <;> simp [z,e,hz]
  have hbound : ∀ j, z j ≤ Y-y i := by
    intro j
    exact (hsz.summable.le_tsum j (fun k _ => hz0 k)).trans_eq hsz.tsum_eq
  have hv : 0 < Y-y i := by linarith [hu i]
  have ha := sum_slope hsz hz0 h hz hv (by linarith) hbound hpz
  rw [div_mul_cancel₀ _ hv.ne'] at ha
  have ht := two_terms h hr.le hr' hi.le (hu i)
  rw [show b+(Y-b)-y i = Y-y i by ring] at ht
  linarith

#print axioms chord
#print axioms two_terms
#print axioms sum_slope
#print axioms cap_sum
end TwoOrdinates
