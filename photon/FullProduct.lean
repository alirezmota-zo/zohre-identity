import ZohrePhoton

/-!
An unordered product of the compensated COMPLEX factors. The hypotheses
about completed beta values and lattice sums are explicit, just as they
are in photon_identity. There is no critical-line hypothesis here.
-/

noncomputable section
namespace Zohre
open Real
variable {ι : Type*} {z : ι → ℂ}

def compensated (s : ℂ) := (1 + 2 / q s) * Complex.exp (-2 / q s)

theorem has_full_product {A b : ℝ}
    (hp : HasProd (fun i => 1 + 2/q (z i)) (A : ℂ))
    (hd : HasSum (fun i => (q (z i))⁻¹) (b : ℂ)) :
    HasProd (fun i => compensated (z i)) (↑(A * exp (-2*b)) : ℂ) := by
  have he := (hd.mul_left (-2 : ℂ)).cexp
  simpa only [compensated, div_eq_mul_inv, Function.comp_apply, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_ofNat] using hp.mul he

theorem photon_full {G θ γ b : ℝ} (k : ℝ) (hθ : 0 < θ)
    (hr : HasSum rad (2*π^2*G/3)) (ha : HasSum ang (π^4*θ^8/60))
    (hv : HasProd (fun i => 1 + 2/q (z i)) (↑(4*G/π) : ℂ))
    (hd : HasSum (fun i => (q (z i))⁻¹) (b : ℂ))
    (hb : b = γ/2 + log (4/π)/2 - 4*log θ) :
    HasProd (fun i => compensated (z i)) (↑(exp (-γ) * quantity k) : ℂ) := by
  have hp := Real.pi_pos
  have he : quantity k = exp γ * (4*G/π * exp (-2*b)) := by
    rw [field_equality hr ha k, mul_left_comm (exp γ), slope_normalisation hθ hb]
    field_simp
  rw [he, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact has_full_product hv hd

theorem photon_projected {G θ γ b : ℝ} (k : ℝ) (hg : 0 < G) (hθ : 0 < θ)
    (hr : HasSum rad (2*π^2*G/3)) (ha : HasSum ang (π^4*θ^8/60))
    (ht : ∀ i, 3/2 ≤ (z i).im) (hs : ∀ i, 0 ≤ (z i).re ∧ (z i).re ≤ 1)
    (hv : HasProd (fun i => 1 + 2/q (z i)) (↑(4*G/π) : ℂ))
    (hd : HasSum (fun i => (q (z i))⁻¹) (b : ℂ))
    (hb : b = γ/2 + log (4/π)/2 - 4*log θ)
    (line : ∀ i, (z i).re = 1/2) :
    quantity k = exp γ * P z :=
  (photon_identity k hg hθ hr ha ht hs hv hd hb).2.2.1.mpr line

end Zohre
#print axioms Zohre.has_full_product
#print axioms Zohre.photon_full
#print axioms Zohre.photon_projected
#check Zohre.photon_full
#check Zohre.photon_projected
