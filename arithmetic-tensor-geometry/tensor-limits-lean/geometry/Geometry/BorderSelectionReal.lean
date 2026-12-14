import Geometry.BorderSelection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The cubic lower bound with a real accuracy parameter -/

namespace TensorLimits.BorderSelection
noncomputable section
variable {N n b r q L : ℕ} {w : ℤ} {K : ℝ}

/-- Real tolerances with the same dyadic final grid and complex border rank. -/
def RealReading (T : Lifts.Cube (Fin N)) (w : ℤ) (K : ℝ) (b r : ℕ) : Prop :=
  ∃ Z : Fin N → Fin N → Fin N → ℚ, (∀ x y z, ∃ u g : ℤ,
    (2:ℚ)^b * Z x y z = u ∧ |(T x y z:ℝ) - Z x y z - w*g| ≤ 1/K) ∧
    (fun x y z => (Z x y z:ℂ)) ∈ closure (Set.range (Lifts.productMap (α:=Fin N) (r:=r)))

theorem RealReading.dyadic {T : Lifts.Cube (Fin N)} (h : RealReading T w K b r)
    (hL : (2:ℝ)^L ≤ K) : Lifts.BorderReading T w (2^L) b r := by
  obtain ⟨Z,hZ,hc⟩ := h
  refine ⟨Z,?_,hc⟩
  intro x y z
  obtain ⟨u,g,hu,hg⟩ := hZ x y z
  refine ⟨u,g,hu,?_⟩
  have he := hg.trans (one_div_le_one_div_of_le (by positivity) hL)
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact he

def lg (x : ℝ) := Real.log x / Real.log 2

theorem dyadic_logs {x : ℝ} (hx : 1 ≤ x) :
    ∃ j : ℕ, 2^j ≤ x ∧ x < 2^(j+1) ∧ (j:ℝ) ≤ lg x ∧ lg x ≤ j+1 := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨j,hj,hj',?_,?_⟩
  · apply (le_div_iff₀ hp).mpr
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) hj
  · apply (div_le_iff₀ hp).mpr
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
      Real.log_le_log (by linarith : 0 < x) hj'.le

theorem budget_transfer {j : ℕ} {H : ℝ}
    (hj : 8 ≤ j) (hlo : (j:ℝ) ≤ H) (hhi : H ≤ j+1)
    (hc : N^2 * j < 2048*r*(b+j)) :
    (N:ℝ)^2 / 2304 < r*(1+b/H) := by
  have hj' : (8:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < H := by linarith
  have hm : 8*H ≤ 9*j := by linarith
  have hc' : (N:ℝ)^2 * j < 2048*r*((b:ℝ)+j) := by exact_mod_cast hc
  have hu : ((N:ℝ)^2 / 2304)*H < r*(H+b) := by
    have ha := mul_le_mul_of_nonneg_left hm (sq_nonneg (N:ℝ))
    have hb := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) r)
    linarith
  have h := (lt_div_iff₀ hp).mpr hu
  rwa [mul_div_assoc,add_div,div_self hp.ne'] at h


open TensorLimits.Selection

def scale (K : ℝ) (w : ℤ) := max (lg K) (lg (w:ℝ))

/-- A common support for every bit permutation, every grid depth, every
integer modulus w ≥ 2 and every real inverse tolerance K ≥ 256. -/
theorem hard_border_real (hn : 8 ≤ n) (π : BitOrder n) (hw : 2 ≤ w)
    (hK : 256 ≤ K) (hr : RealReading (hardCube hn π) w K b r) :
    ((2:ℝ)^n)^2 / 2304 < r*(1+b/scale K w) := by
  have hw' : (2:ℝ) ≤ w := by exact_mod_cast hw
  obtain ⟨L,hl,hl',el,el'⟩ := dyadic_logs (by linarith : 1 ≤ K)
  obtain ⟨q,hq,_,eq,eq'⟩ := dyadic_logs (by linarith : 1 ≤ (w:ℝ))
  have hL : 8 ≤ L := by
    by_contra! h
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show L+1 ≤ 8 by omega)
    norm_num at hp
    linarith
  have hwq : 2^q ≤ w.natAbs := by
    have hh : (2:ℤ)^q ≤ w := by exact_mod_cast hq
    have hwq' := hh.trans (le_abs_self w)
    rw [←Int.natCast_natAbs] at hwq'
    exact_mod_cast hwq'
  have hb := hard_border_independent hn π hL (le_refl _) hw hwq (hr.dyadic hl)
  have lo : ((max L q:ℕ):ℝ) ≤ scale K w := by
    rw [Nat.cast_max]
    exact max_le_max el eq
  have hi : scale K w ≤ ((max L q:ℕ):ℝ)+1 := by
    rw [Nat.cast_max]
    exact max_le (el'.trans (add_le_add_left (le_max_left _ _) _))
      (eq'.trans (add_le_add_left (le_max_right _ _) _))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    budget_transfer (hL.trans (le_max_left _ _)) lo hi hb

end
end TensorLimits.BorderSelection

