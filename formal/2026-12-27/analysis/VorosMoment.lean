import VorosTail

/-!
# Uniform subset moments for every finite real p ≥ 1

Section 6 of Pointwise smoothing and dyadic moments of Voros coefficients.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Finset

variable {ι : Type} {s e : Finset ι} {Z r : ι → ℝ} {B C c T p K R y L x : ℝ}

def moment (e : Finset ι) (r : ι → ℝ) (p : ℝ) : ℝ :=
  ((∑ i ∈ e, |r i| ^ p) / e.card) ^ p⁻¹

/-- A high sample can pay for its p-th power out of the exponential tail.
The cutoff also accounts for the relative subset size through log R. -/
theorem high_power (hp : 1 ≤ p) (hR : 1 ≤ R) (hK : 0 < K)
    (hc : 2*p + log R ≤ c/2 * K) (hy : K ≤ y) :
    ((y / K)^2)^p ≤ exp (c/2 * y) / R := by
  have hy' := hK.trans_le hy
  have hu : 1 ≤ y/K := (one_le_div hK).mpr hy
  have hR' : 0 < R := by linarith
  rw [rpow_def_of_pos (by positivity), log_pow, ← exp_log hR', ← exp_sub, exp_le_exp]
  norm_num
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < y/K by positivity))
    (show 0 ≤ 2*p by linarith)
  have h2 := mul_le_mul_of_nonneg_left hu (log_nonneg hR)
  have h3 := mul_le_mul_of_nonneg_right hc (show 0 ≤ y/K by positivity)
  rw [mul_assoc (c/2), mul_div_cancel₀ _ hK.ne'] at h3
  linarith only [h1,h2,h3,hp]

theorem power_cost (hx : 0 ≤ x) (hz : L*x ≤ y^2) (hy : 0 ≤ y)
    (hL : 0 < L) (hp : 1 ≤ p) (hR : 1 ≤ R) (hK : 0 < K)
    (hc : 2*p + log R ≤ c/2 * K) :
    x^p ≤ (K^2/L)^p * (1 + exp (c/2 * y) / R) := by
  have hR' : 0 < R := by linarith
  have hp' : 0 ≤ p := by linarith
  by_cases hsmall : y ≤ K
  · have hh : x ≤ K^2/L := (le_div_iff₀ hL).mpr (by nlinarith)
    exact (rpow_le_rpow hx hh hp').trans
      (le_mul_of_one_le_right (by positivity) (by simp; positivity))
  have he : x ≤ (K^2/L) * (y/K)^2 := by
    rw [show (K^2/L) * (y/K)^2 = y^2/L by field_simp]
    exact (le_div_iff₀ hL).mpr (by rwa [mul_comm])
  refine (rpow_le_rpow hx he hp').trans ?_
  rw [mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left ((high_power hp hR hK hc (le_of_not_ge hsmall)).trans
      (by linarith)) (by positivity)

/-- Uniform subset estimate with an explicit constant independent of p and
of the set. L can be log N, or any positive common lower scale. -/
theorem subset_moment (ht : Tail s Z c C) (hc : 0 < c) (hC : 1 ≤ C)
    (he : e ⊆ s) (he' : e.Nonempty) (hL : 0 < L)
    (hz : ∀ i ∈ s, L * |r i| ≤ |Z i|) (hp : 1 ≤ p) :
    moment e r p ≤ 2 * (2/c * (2 + log C))^2 *
      (p + log (2 * s.card / e.card))^2 / L := by
  let N : ℝ := s.card
  let H : ℝ := e.card
  have hH : 0 < H := by unfold H; exact_mod_cast card_pos.mpr he'
  have hNH : H ≤ N := by unfold H N; exact_mod_cast card_le_card he
  have hN := hH.trans_le hNH
  have hC' : 0 < C := by linarith
  have hp' : 0 < p := by linarith
  let R := 2*C*N/H
  let K := 2/c * (2 + log C) * (p + log (2*N/H))
  have hR : 1 ≤ R := (one_le_div hH).mpr (by nlinarith)
  have hR' : 0 < R := by linarith
  have hl := log_nonneg ((one_le_div hH).mpr (show H ≤ 2*N by linarith))
  have hlC := log_nonneg hC
  have hK : 0 < K := by unfold K; positivity
  have hpay : 2*p + log R ≤ c/2*K := by
    rw [show R = C*(2*N/H) by unfold R; ring, log_mul hC'.ne' (by positivity)]
    unfold K
    rw [← mul_assoc, ← mul_assoc, show c/2*(2/c) = 1 by field_simp]
    nlinarith
  let A := K^2 / L
  have hA : 0 < A := by unfold A; positivity
  have hpt (i) (hi : i ∈ e) :
      |r i|^p ≤ A^p * (1 + exp (c/2 * √|Z i|) / R) :=
    power_cost (abs_nonneg _) (by rw [sq_sqrt (abs_nonneg _)]; exact hz i (he hi))
      (sqrt_nonneg _) hL hp hR hK hpay
  have hw : (∑ i ∈ e, exp (c/2 * √|Z i|)) ≤ H * R := by
    refine (exp_sum ht hC'.le he).trans ?_
    change 2 * √(C*N*H) ≤ H*R
    rw [show H*R = 2*C*N by unfold R; field_simp]
    have ha : H ≤ C*N := by nlinarith
    nlinarith [sq_sqrt (show 0 ≤ C*N*H by positivity),
      mul_le_mul_of_nonneg_left ha (show 0 ≤ C*N by positivity)]
  have hs : (∑ i ∈ e, |r i|^p) / H ≤ 2 * A^p := by
    apply (div_le_iff₀ hH).mpr
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    simp only [div_eq_mul_inv _ R, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    change A^p * (H + _) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hR').mpr hw)
      (show 0 ≤ A^p by positivity)]
  have h2 : (2:ℝ) ≤ 2^p := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp
  have ha : (∑ i ∈ e, |r i|^p) / H ≤ (2*A)^p := by
    rw [mul_rpow (by norm_num) hA.le]
    exact hs.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hb := rpow_le_rpow (by positivity) ha (inv_nonneg.mpr hp'.le)
  rw [rpow_rpow_inv (by positivity) hp'.ne'] at hb
  refine hb.trans_eq ?_
  change 2 * ((2/c * (2+log C) * (p + log (2*N/H)))^2/L) =
    2 * (2/c * (2+log C))^2 * (p + log (2*N/H))^2/L
  ring

theorem moment_of_split (hB : 1 ≤ B) (hT : 3 ≤ T) (hs : Split s Z B T)
    (he : e ⊆ s) (he' : e.Nonempty) (hL : 0 < L)
    (hz : ∀ i ∈ s, L * |r i| ≤ |Z i|) (hp : 1 ≤ p) :
    moment e r p ≤ 2 * (4*B * (2 + log (exp 3 + 1)))^2 *
      (p + log (2 * s.card / e.card))^2 / L := by
  have hb : 0 < B := by linarith
  have h := subset_moment (tail_of_split hB hT hs) (by positivity)
    (by linarith [exp_pos 3]) he he' hL hz hp
  rwa [show (2:ℝ)/(1/(2*B)) = 4*B by field_simp; ring] at h

#print axioms high_power
#print axioms power_cost
#print axioms subset_moment
#print axioms moment_of_split
end Voros
