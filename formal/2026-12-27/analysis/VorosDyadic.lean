import VorosMoment
import Mathlib.Analysis.Complex.Basic

/-!
# Dyadic lower bounds and uniform two-sided estimates

Section 6. Isolation records first-frequency, interference, Riemann sum
and squared approximation estimates as separate inputs. No assertion about
the location or ordinates of zeta zeros is assumed by the Lean environment.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Finset Filter

variable {ι : Type} {s e : Finset ι} {Z r : ι → ℝ} {B T p L W b : ℝ}

/-- b is the absolute value of the first coefficient. F is its isolated
term after taking the real part, I the full integral. The last estimate
can be secured by fixing Y large and then taking N sufficiently large. -/
def Isolation (s : Finset ι) (Z : ι → ℝ) (b W : ℝ) : Prop :=
  ∃ (P : ι → ℝ) (w : ι → ℂ) (F I : ℂ),
    ‖F‖ = b/2 ∧ ‖F-I‖ ≤ 19*b/40 ∧
    ‖I - ∑ i ∈ s, (P i : ℂ)*w i‖ ≤ b/160 ∧
    (∀ i ∈ s, ‖w i‖ ≤ W/s.card) ∧
    ∑ i ∈ s, (Z i - P i)^2 ≤ s.card * (b/(160*W))^2

theorem l1_of_l2 {g : ι → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hg : ∑ i ∈ s, (g i)^2 ≤ s.card * d^2) :
    ∑ i ∈ s, |g i| ≤ s.card * d := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |g i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  have h1 := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) s.card)
  nlinarith [show 0 ≤ (s.card : ℝ)*d by positivity]

theorem isolated_l1 (hs : s.Nonempty) (hb : 0 < b) (hw : 0 < W)
    (hi : Isolation s Z b W) :
    b/(80*W) ≤ (∑ i ∈ s, |Z i|) / s.card := by
  obtain ⟨P,w,F,I,hF,hI,hS,hW,hE⟩ := hi
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hP : 3*b/160 ≤ ‖∑ i ∈ s, (P i : ℂ)*w i‖ := by
    have h1 := norm_sub_norm_le F I
    have h2 := norm_sub_norm_le I (∑ i ∈ s, (P i : ℂ)*w i)
    linarith
  have hU : 3*b/160 ≤ (∑ i ∈ s, |P i|) * (W/s.card) := by
    refine hP.trans ((norm_sum_le _ _).trans ?_)
    rw [sum_mul]
    refine sum_le_sum (fun i hi => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hW i hi) (abs_nonneg _)
  have hd : ∑ i ∈ s, |Z i - P i| ≤ s.card * (b/(160*W)) :=
    l1_of_l2 (g := fun i => Z i - P i) (by positivity) hE
  have hu : ∑ i ∈ s, |P i| ≤ ∑ i ∈ s, |Z i| + ∑ i ∈ s, |Z i - P i| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith [abs_sub_abs_le_abs_sub (P i) (Z i), abs_sub_comm (P i) (Z i)]
  field_simp at hU hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hu hw.le]

theorem mean_le_moment (hs : s.Nonempty) (hp : 1 ≤ p) :
    (∑ i ∈ s, |r i|) / s.card ≤ moment s r p := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hp' : 0 < p := by linarith
  have hw : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hv := (convexOn_rpow hp).map_sum_le (p := fun i => |r i|)
    (fun i _ => inv_nonneg.mpr hn.le) hw (fun i _ => Set.mem_Ici.mpr (abs_nonneg (r i)))
  simp only [smul_eq_mul, ← mul_sum] at hv
  simp only [← div_eq_inv_mul] at hv
  have h := rpow_le_rpow (by positivity) hv (inv_nonneg.mpr hp'.le)
  rwa [rpow_rpow_inv (by positivity) hp'.ne'] at h

theorem lower_moment (hs : s.Nonempty) (hb : 0 < b) (hw : 0 < W)
    (hi : Isolation s Z b W) (hp : 1 ≤ p) (hL : 0 < L)
    (hz : ∀ i ∈ s, |Z i| ≤ 2 * L * |r i|) :
    b/(160*W) / L ≤ moment s r p := by
  have h1 := isolated_l1 hs hb hw hi
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have h2 := sum_le_sum hz
  rw [← mul_sum] at h2
  have h3 := h1.trans (div_le_div_of_nonneg_right h2 hn.le)
  rw [mul_div_assoc] at h3
  refine le_trans ?_ (mean_le_moment hs hp)
  rw [div_le_iff₀ hL]
  rw [show b/(160*W) = b/(80*W)/2 by ring]
  linarith

def block (N : ℕ) := Ico N (2*N)
def scaled (r : ℕ → ℝ) (n : ℕ) := (-1 : ℝ)^n * log n * r n

theorem block_card (N : ℕ) : (block N).card = N := by
  rw [block, Nat.card_Ico]; omega

theorem scales {N : ℕ} (hN : 2 ≤ N) (r : ℕ → ℝ) (i : ℕ) (hi : i ∈ block N) :
    log N * |r i| ≤ |scaled r i| ∧ |scaled r i| ≤ 2 * log N * |r i| := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hni : (N:ℝ) ≤ i := by exact_mod_cast h1
  have hui : (i:ℝ) ≤ (N:ℝ)^2 := by
    have hu : (i:ℝ) ≤ 2*N := by exact_mod_cast h2.le
    nlinarith [show (2:ℝ) ≤ N by exact_mod_cast hN]
  have hl := log_le_log (by linarith) hni
  have hu := log_le_log (by linarith) hui
  rw [log_pow, Nat.cast_ofNat] at hu
  rw [scaled, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg ((log_pos hn).le.trans hl)]
  exact ⟨mul_le_mul_of_nonneg_right hl (abs_nonneg _),
    mul_le_mul_of_nonneg_right hu (abs_nonneg _)⟩

/-- The block estimate is simultaneous for all finite real p ≥ 1.
The upper bound also holds on every nonempty subset. -/
theorem dyadic {N : ℕ} {r : ℕ → ℝ} (hN : 2 ≤ N) (hB : 1 ≤ B) (hT : 3 ≤ T)
    (hs : Split (block N) (scaled r) B T) (hb : 0 < b) (hw : 0 < W)
    (hi : Isolation (block N) (scaled r) b W) (hp : 1 ≤ p) :
    b/(160*W) / log N ≤ moment (block N) r p ∧
    ∀ e : Finset ℕ, e ⊆ block N → e.Nonempty → moment e r p ≤
      2 * (4*B * (2 + log (exp 3 + 1)))^2 * (p + log (2*N/e.card))^2 / log N := by
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have he : (block N).Nonempty := card_pos.mp (by rw [block_card]; omega)
  refine ⟨lower_moment he hb hw hi hp (log_pos hn) (fun i hi => (scales hN r i hi).2), ?_⟩
  intro e he hne
  simpa only [block_card] using moment_of_split hB hT hs he hne (log_pos hn)
    (fun i hi => (scales hN r i hi).1) hp

#print axioms l1_of_l2
#print axioms isolated_l1
#print axioms mean_le_moment
#print axioms lower_moment
#print axioms block_card
#print axioms scales
#print axioms dyadic
end Voros

