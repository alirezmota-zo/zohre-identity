import VorosUniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Logarithmic Riemann sums for the projected frequency

Section 6. The integrand may vary with the block. The estimate only uses
the common modulus and Lipschitz bounds for a fixed cutoff.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Filter Finset MeasureTheory
open scoped Topology

variable {N i : ℕ} {C a d z : ℝ} {g : ℝ → ℂ}

theorem mesh (hN : 0 < N) (hi : N ≤ i) :
    let a := offsets N i
    let d := offsets N (i+1)
    0 ≤ d-a ∧ d-a ≤ (i:ℝ)⁻¹ ∧ (i:ℝ)⁻¹ - (d-a) ≤ ((i:ℝ)⁻¹)^2 := by
  have h : (0:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < i := by exact_mod_cast (hN.trans_le hi)
  have he : offsets N (i+1) - offsets N i = log (1 + (i:ℝ)⁻¹) := by
    unfold offsets
    rw [← log_div (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    congr 1
    field_simp
  dsimp only
  rw [he]
  have hh : (0:ℝ) < 1 + (i:ℝ)⁻¹ := by positivity
  refine ⟨log_nonneg (by simp), by linarith [log_le_sub_one_of_pos hh], ?_⟩
  have hl := one_sub_inv_le_log_of_pos hh
  have hx : (i:ℝ)⁻¹ - (1 - (1+(i:ℝ)⁻¹)⁻¹) ≤ ((i:ℝ)⁻¹)^2 := by
    have hk : (1+(i:ℝ)⁻¹)⁻¹ ≤ ((i:ℝ)⁻¹)^2+1-(i:ℝ)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hh]
      nlinarith [show 0 ≤ ((i:ℝ)⁻¹)^3 by positivity]
    linarith only [hk]
  linarith only [hx,hl]

theorem interval_error (hC : 0 ≤ C) (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ C) (hl : ∀ x y, ‖g x - g y‖ ≤ C * |x-y|)
    (ha : 0 ≤ d-a) (hd : d-a ≤ z) (hz : z-(d-a) ≤ z^2) :
    ‖(∫ x in a..d, g x) - z • g a‖ ≤ 2*C*z^2 := by
  have hpos : 0 ≤ z := ha.trans hd
  have hu : ‖(∫ x in a..d, g x) - (d-a) • g a‖ ≤ C*z^2 := by
    rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
      (hg.intervalIntegrable a d) intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C*z) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le (by linarith : a ≤ d)] at hx
      refine (hl x a).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      linarith [hx.2]
    · rw [abs_of_nonneg ha, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hv : ‖(d-a) • g a - z • g a‖ ≤ z^2*C := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    exact mul_le_mul (by linarith) (hb _) (norm_nonneg _) (sq_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((d-a) • g a) _).trans
    ((add_le_add hu hv).trans_eq (by ring))

theorem log_quadrature (hN : 0 < N) (hC : 0 ≤ C) (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ C) (hl : ∀ x y, ‖g x - g y‖ ≤ C * |x-y|) :
    ‖(∫ x in (0:ℝ)..log 2, g x) -
      ∑ i ∈ block N, (i:ℝ)⁻¹ • g (offsets N i)‖ ≤ 2*C/N := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := offsets N) (μ := volume) (show N ≤ 2*N by omega)
    (fun _ _ => hg.intervalIntegrable _ _)
  have h0 : offsets N N = 0 := by rw [offsets, div_self hp.ne', log_one]
  have h2 : offsets N (2*N) = log 2 := by
    rw [offsets, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hp.ne']
  rw [h0,h2] at hsum
  rw [← hsum, block, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => 2*C*((N:ℝ)⁻¹)^2) ?_) ?_
  · intro i hi
    have hni := (mem_Ico.mp hi).1
    obtain ⟨ha,hd,hz⟩ := mesh hN hni
    refine (interval_error hC hg hb hl ha hd hz).trans ?_
    have hh : (N:ℝ) ≤ i := by exact_mod_cast hni
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hp hh) 2) (by positivity)
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*N-N = N by omega]
    exact le_of_eq (by field_simp)

variable {κ : Type} {F : ℕ → Finset κ} {U : ℕ → κ → ℝ}
  {f : κ → ℝ} {b W : ℝ}

/-- For each fixed cutoff the same bound C must hold for all large N.
The principal-frequency and interference estimates are integral inputs. -/
def IntegralProjection (F : ℕ → Finset κ) (U : ℕ → κ → ℝ) (f : κ → ℝ) (b W : ℝ) : Prop :=
  ∀ u : ℝ, 3 ≤ u → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∃ (g : ℝ → ℂ) (q : ℕ → ℂ) (J : ℂ), Continuous g ∧
      (∀ x, ‖g x‖ ≤ C) ∧ (∀ x y, ‖g x - g y‖ ≤ C * |x-y|) ∧
      ‖J‖ = b/2 ∧ ‖J - (∫ x in (0:ℝ)..log 2, g x)‖ ≤ 19*b/40 ∧
      ∀ i ∈ block N, ‖q i‖ ≤ W ∧
        g (offsets N i) = ((∑ j ∈ low (F N) f u, U i j : ℝ) : ℂ)*q i

theorem projection_of_integral (h : IntegralProjection F U f b W) (hb : 0 < b) : Projection F U f b W := by
  intro u hu
  obtain ⟨C,hC,hg⟩ := h u hu
  have ht := (tendsto_const_nhds (x := 2*C)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hg, eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (show 0 < b/160 by positivity))] with N hN hn he
  obtain ⟨g,q,J,hg,hbnd,hl,hJ,hI,hq⟩ := hN
  refine ⟨fun i => (i:ℝ)⁻¹ • q i,J,(∫ x in (0:ℝ)..log 2, g x),hJ,hI,?_,?_⟩
  · have heq : ∑ i ∈ block N,
        ((∑ j ∈ low (F N) f u, U i j : ℝ) : ℂ) * ((i:ℝ)⁻¹ • q i) =
        ∑ i ∈ block N, (i:ℝ)⁻¹ • g (offsets N i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [(hq i hi).2, mul_smul_comm]
    rw [heq]
    exact (log_quadrature hn hC hg hbnd hl).trans he.le
  · intro i hi
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hn)
    have hh : (N:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hp hh) (hq i hi).1 (norm_nonneg _) (by positivity)

#print axioms mesh
#print axioms interval_error
#print axioms log_quadrature
#print axioms projection_of_integral
end Voros
