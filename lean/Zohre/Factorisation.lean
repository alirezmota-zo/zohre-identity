import Zohre.Pairing

/-! Absolute summability of the paired reciprocals. The residual
exponential is eliminated by reflection and differentiation at zero. -/
open Complex Complex.Hadamard Filter Set
open scoped Topology
noncomputable section
namespace Zohre

def coeff (i : Upper) := (rho i * (1-rho i))⁻¹

lemma coeff_sum : Summable coeff := by
  have h := summable_riemannXi_divisorZeroIndex₀_norm_inv_sq
  have h1 := h.comp_injective (i := fun i : Upper => i.val) Subtype.val_injective
  have hr : Function.Injective (fun i : Upper => reflect i.val) := by
    intro i j e
    exact Subtype.ext (by simpa using congrArg reflect e)
  have h2 := h.comp_injective hr
  apply Summable.of_norm
  apply (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  change ‖coeff i‖ ≤ ‖rho i‖⁻¹^2 + ‖1-rho i‖⁻¹^2
  rw [coeff, norm_inv, norm_mul, mul_inv]
  nlinarith [sq_nonneg (‖rho i‖⁻¹ - ‖1-rho i‖⁻¹), sq_nonneg ‖rho i‖⁻¹,
    sq_nonneg ‖1-rho i‖⁻¹]

theorem regroup (s : ℂ) (i : Upper) :
    weier s i.val * weier s (reflect i.val) =
      pair s i.val * exp (s * coeff i) := by
  have h0 : rho i ≠ 0 := i.val.property
  have h1 : 1 - rho i ≠ 0 := sub_ne_zero.mpr (point_ne_one i.val).symm
  rw [weier_eq, weier_eq, point_reflect, mul_mul_mul_comm, ← exp_add, pair, coeff]
  change (1 - s / rho i)*(1 - s / (1 - rho i)) *
    exp (s / rho i + s / (1 - rho i)) =
    (1 + s*(s-1)/(rho i*(1-rho i))) * exp (s * (rho i*(1-rho i))⁻¹)
  congr 1
  · field_simp; ring
  · congr 1; field_simp; ring

theorem with_exponential :
    ∃ b : ℂ, ∀ s : ℂ, HasProd (fun i : Upper => pair s i.val) (X s * exp (b*s)) := by
  obtain ⟨c,h⟩ := canonical
  refine ⟨-c - ∑' i, coeff i, fun s => ?_⟩
  have hx := (coeff_sum.hasSum.mul_left s).cexp
  have hg := cquotient (group_pairs (h s)) hx (exp_ne_zero _)
  rw [mul_div_assoc, ← exp_sub, show -(c*s) - s * ∑' i, coeff i =
    (-c - ∑' i, coeff i) * s by ring] at hg
  apply hg.congr_fun
  intro i
  rw [regroup, Function.comp_apply, mul_div_cancel_right₀ _ (exp_ne_zero _)]

/-- Equation (4), including convergence, for every complex argument. -/
theorem hadamard (s : ℂ) :
    HasProd (fun i : Upper => 1 + s*(s-1)/(rho i*(1-rho i))) (X s) := by
  obtain ⟨b,h⟩ := with_exponential
  have he (z : ℂ) : X z * exp (b*z) = X z * exp (b*(1-z)) := by
    have h' := h (1-z)
    rw [X_symm] at h'
    apply (h z).unique
    apply h'.congr_fun
    intro i
    unfold pair
    ring
  have hv : (fun z : ℂ => exp (b*z)) =ᶠ[𝓝 (0:ℂ)] (fun z => exp (b*(1-z))) := by
    have hc : Continuous X := continuous_const.mul differentiable_riemannXi.continuous
    filter_upwards [hc.continuousAt.eventually_ne (show X 0 ≠ 0 by simp)] with z hz
    exact mul_left_cancel₀ hz (he z)
  have hb : b = 0 := by
    have h0 : exp (b*(1-0)) = 1 := by simpa using (he 0).symm
    have d1 := ((hasDerivAt_id' (0:ℂ)).const_mul b).cexp
    have d2 := (((hasDerivAt_id' (0:ℂ)).const_sub 1).const_mul b).cexp
    have heq := d1.unique (d2.congr_of_eventuallyEq hv)
    rw [h0] at heq
    simp at heq
    linear_combination heq / 2
  have ht := h s
  rw [hb, zero_mul, exp_zero, mul_one] at ht
  exact ht

theorem analytic_products : XiProducts (fun i : Upper => rotate (rho i)) := by
  have eval (s : ℂ) :
      HasProd (fun i : Upper => ‖shift (rotate (rho i)) (4*s*(s-1))‖) ‖X s‖ := by
    apply (hadamard s).norm.congr_fun
    intro i
    exact congrArg norm (pair_shift s i.val).symm
  constructor
  · have h := eval 2
    rw [X_two, norm_div, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat,
      show 4*(2:ℂ)*(2-1)=8 by norm_num] at h
    exact h
  · have h := eval 3
    rw [X_three, norm_div, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_ofNat, show 4*(3:ℂ)*(3-1)=24 by norm_num] at h
    exact h
  · have h := eval 4
    rw [X_four, norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_ofNat, Complex.norm_ofNat, show 4*(4:ℂ)*(4-1)=48 by norm_num] at h
    exact h

theorem criterion_unconditional :
    zohreProduct rho ≤ 8/15 ∧ (zohreProduct rho = 8/15 ↔ RiemannHypothesis) :=
  criterion zeros analytic_products

theorem companion :
    (∏' p : Nat.Primes, (1 - 1 / ((p : ℝ)^2 + (p : ℝ) + 1))^2) *
    (∏' i, ‖1 - 36 / (6 + rho i * (1 - rho i))^2‖) = (8 : ℝ) / 15 :=
  fullIdentity zeros analytic_products

end Zohre
