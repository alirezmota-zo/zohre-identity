import Zohre
import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
Use the analytic zero divisor of ξ. Reflection acts on the point of a
divisor index and preserves its finite multiplicity index.
-/
open Complex Complex.Hadamard Filter Set
open scoped Topology
noncomputable section
namespace Zohre

abbrev Zero := divisorZeroIndex₀ riemannXi Set.univ
abbrev point (p : Zero) := divisorZeroIndex₀_val p
def mult (s : ℂ) := (MeromorphicOn.divisor riemannXi Set.univ s).toNat

theorem order_finite (s : ℂ) : analyticOrderAt riemannXi s ≠ ⊤ :=
  analyticOrderAt_ne_top_of_exists_ne_zero differentiable_riemannXi riemannXi_nontrivial s

theorem mult_order (s : ℂ) : mult s = analyticOrderNatAt riemannXi s := by
  have h : AnalyticOnNhd ℂ riemannXi univ := fun z _ => differentiable_riemannXi.analyticAt z
  rw [mult, MeromorphicOn.AnalyticOnNhd.divisor_apply h (mem_univ s),
    ← Nat.cast_analyticOrderNatAt (order_finite s)]
  simp

theorem mult_pos (s : ℂ) : 0 < mult s ↔ riemannXi s = 0 := by
  rw [mult_order, Nat.pos_iff_ne_zero]
  have h := (differentiable_riemannXi.analyticAt s).analyticOrderAt_eq_zero
  rw [← Nat.cast_analyticOrderNatAt (order_finite s)] at h
  simpa using not_congr h

theorem root_xi (p : Zero) : riemannXi (point p) = 0 :=
  (mult_pos _).mp (Nat.zero_lt_of_lt p.val.snd.isLt)

theorem xi_one : riemannXi 1 = 1/2 := by
  simpa [riemannXi_zero] using riemannXi_one_sub 0

theorem point_ne_one (p : Zero) : point p ≠ 1 := by
  intro he
  have h := root_xi p
  rw [he, xi_one] at h
  norm_num at h

theorem zeta_zero_of_xi {s : ℂ} (hs : riemannXi s = 0) : riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num [riemannXi_zero] at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num [xi_one] at hs
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, div_eq_zero_iff] at hs
  have hn := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have hz : completedRiemannZeta s = 0 :=
    (mul_eq_zero.mp (hs.resolve_right (by norm_num))).resolve_left hn
  rw [riemannZeta_def_of_ne_zero h0, hz, zero_div]

theorem strip (p : Zero) : 0 < (point p).re ∧ (point p).re < 1 := by
  have h (s : ℂ) (hs : riemannXi s = 0) : s.re < 1 :=
    lt_of_not_ge fun hn => riemannZeta_ne_zero_of_one_le_re hn (zeta_zero_of_xi hs)
  refine ⟨?_, h _ (root_xi p)⟩
  have hr := h (1 - point p) (by rw [riemannXi_one_sub, root_xi])
  rw [sub_re, one_re] at hr
  linarith

theorem xi_of_zeta {s : ℂ} (hs : riemannZeta s = 0)
    (hn : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) : riemannXi s = 0 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num [riemannZeta_zero] at hs
  have hg : Gammaℝ s ≠ 0 := by
    intro h
    obtain ⟨n, hn'⟩ := Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => simp [h0] at hn'
    | succ n => exact hn ⟨n, by rw [hn', Nat.cast_succ]; ring⟩
  rw [riemannZeta_def_of_ne_zero h0, div_eq_zero_iff] at hs
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hs.resolve_right hg, mul_zero, zero_div]

/-- The order used for each index agrees with the order of the zeta zero itself. -/
theorem zeta_multiplicity (p : Zero) :
    mult (point p) = analyticOrderNatAt riemannZeta (point p) := by
  let s := point p
  have h0 : s ≠ 0 := p.property
  have h1 : s ≠ 1 := point_ne_one p
  let u : ℂ → ℂ := fun z => (Gammaℝ z)⁻¹ * 2 / (z * (z - 1))
  have hu : AnalyticAt ℂ u s :=
    ((differentiable_Gammaℝ_inv.analyticAt s).mul analyticAt_const).div
      (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
      (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have hn : u s ≠ 0 := div_ne_zero
    (mul_ne_zero (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos (strip p).1)) (by norm_num))
    (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have he : riemannZeta =ᶠ[𝓝 s] (riemannXi * u) := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with z hz hz'
    rw [Pi.mul_apply, riemannZeta_def_of_ne_zero hz, riemannXi_eq_mul_completedRiemannZeta hz hz']
    have : z - 1 ≠ 0 := sub_ne_zero.mpr hz'
    unfold u
    field_simp
  rw [mult_order]
  have ho := analyticOrderAt_congr he
  rw [analyticOrderAt_mul (differentiable_riemannXi.analyticAt s) hu,
    hu.analyticOrderAt_eq_zero.mpr hn, add_zero] at ho
  exact congrArg ENat.toNat ho.symm

theorem mult_reflect (s : ℂ) : mult (1 - s) = mult s := by
  have h : analyticOrderAt riemannXi (1-s) = analyticOrderAt riemannXi s := by
    let f := fun z : ℂ => 1 - z
    rw [← analyticOrderAt_comp_of_deriv_ne_zero (g := f) (z₀ := s)
      (by unfold f; fun_prop) (by simp [f, deriv_const_sub_id])]
    exact analyticOrderAt_congr (Eventually.of_forall fun z => riemannXi_one_sub z)
  rw [mult_order, mult_order]
  exact congrArg ENat.toNat h

def reflect (p : Zero) : Zero :=
  ⟨⟨1 - point p, ⟨p.val.snd.val, show _ < mult (1 - point p) by
      rw [mult_reflect]; exact p.val.snd.isLt⟩⟩,
    sub_ne_zero.mpr (point_ne_one p).symm⟩

@[simp] theorem point_reflect (p : Zero) : point (reflect p) = 1 - point p := rfl

@[simp] theorem reflect_twice (p : Zero) : reflect (reflect p) = p := by
  have he : point (reflect (reflect p)) = point p := by simp
  exact Subtype.ext (Sigma.ext he ((Fin.heq_ext_iff (congrArg mult he)).mpr rfl))

theorem strip_rot (p : Zero) : 4*(rotate (point p)).im^2 < 1 := by
  have hs := strip p
  change 4*(1/2 - (point p).re)^2 < 1
  nlinarith [mul_pos hs.1 (sub_pos.mpr hs.2)]

theorem rotate_base (s : ℂ) : base (rotate s) = 4*s*(1-s) := by
  unfold base rotate
  apply Complex.ext <;> norm_num [pow_two, mul_re, mul_im] <;> ring

def X (s : ℂ) := 2 * riemannXi s
@[simp] theorem X_zero : X 0 = 1 := by norm_num [X,riemannXi_zero]
@[simp] theorem X_one : X 1 = 1 := by norm_num [X,xi_one]
@[simp] theorem X_symm (s : ℂ) : X (1-s) = X s := by simp [X,riemannXi_one_sub]

theorem X_two : X 2 = (Real.pi : ℂ) / 3 := by
  rw [X, riemannXi_eq_mul_completedRiemannZeta (by norm_num) (by norm_num), completedRiemannZeta_two]
  ring

theorem X_eq {s : ℂ} (hs : 1 < s.re) : X s = s * (s - 1) * s.Gammaℝ * riemannZeta s := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hg : s.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [X, riemannXi_eq_mul_completedRiemannZeta h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp

theorem X_three : X 3 = 3 * riemannZeta 3 / (Real.pi : ℂ) := by
  have hg := Gammaℝ_add_two (s := 1) (by norm_num)
  rw [Gammaℝ_one, show (1:ℂ)+2=3 by norm_num] at hg
  rw [X_eq (by norm_num), hg]
  ring

theorem X_four : X 4 = 2*(Real.pi : ℂ)^2/15 := by
  have h : Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by norm_num [Gammaℝ, cpow_neg_one]
  have hg := Gammaℝ_add_two (s := 2) (by norm_num)
  rw [h, show (2:ℂ)+2=4 by norm_num] at hg
  have hn : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [X_eq (by norm_num), hg, riemannZeta_four]
  field_simp
  ring
end Zohre
