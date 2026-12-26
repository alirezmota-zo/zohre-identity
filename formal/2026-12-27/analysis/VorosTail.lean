import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform tails from the scaled high-frequency estimate

Section 6 of Pointwise smoothing and dyadic moments of Voros coefficients.
The cutoff variable is t = log Y. The decomposition is an analytic input.
All constants below are independent of block size and of the samples.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Finset

variable {ι : Type} {s e : Finset ι} {Z : ι → ℝ} {B C c T : ℝ}

/-- The low part includes the pointwise expansion error. At the last
cutoff there is no remaining high part. -/
def Split (s : Finset ι) (Z : ι → ℝ) (B T : ℝ) : Prop :=
  ∀ t : ℝ, 3 ≤ t → t ≤ T →
  ∃ P : ι → ℝ, (∀ i ∈ s, |P i| ≤ B * t^2) ∧
    (∑ i ∈ s, (Z i - P i)^2) ≤ s.card * (B * t^2) * exp (-t) ∧
    (t = T → ∀ i ∈ s, P i = Z i)

/-- Nonstrict level sets. This suffices for the strict tail estimate as well. -/
def Tail (s : Finset ι) (Z : ι → ℝ) (c C : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u →
  ((s.filter (fun i => u ≤ |Z i|)).card : ℝ) * exp (c * √u) ≤ C * s.card

theorem tail_of_split (hB : 1 ≤ B) (hT : 3 ≤ T) (hs : Split s Z B T) :
    Tail s Z (1/(2*B)) (exp 3 + 1) := by
  intro u hu
  let t := 1/(2*B) * √u
  let F := s.filter fun i => u ≤ |Z i|
  have hb : 0 < B := by linarith
  have hf : F ⊆ s := filter_subset _ _
  change (F.card : ℝ) * exp t ≤ _
  by_cases hsmall : t < 3
  · rw [mul_comm (exp 3 + 1)]
    exact mul_le_mul (by exact_mod_cast card_le_card hf)
      ((exp_le_exp.mpr hsmall.le).trans (by linarith)) (exp_pos t).le (by positivity)
  have ht : 3 ≤ t := le_of_not_gt hsmall
  have hu' : 2 * (B * t^2) ≤ u := by
    calc
      _ = u / (2 * B) := by unfold t; rw [mul_pow, sq_sqrt hu]; field_simp
      _ ≤ u := div_le_self hu (by linarith)
  have hp : 2 ≤ u := by
    have hx : (1:ℝ) ≤ t^2 := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hB hx
    linarith
  by_cases hcut : T ≤ t
  · obtain ⟨P,hP,_,hend⟩ := hs T hT le_rfl
    have hzero : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨his,huZ⟩ := mem_filter.mp hi
      have hz := hP i his
      rw [hend rfl i his] at hz
      have hle := mul_le_mul_of_nonneg_left (show T^2 ≤ t^2 by nlinarith) hb.le
      linarith
    rw [hzero, card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨P,hP,hE,_⟩ := hs t ht (le_of_not_ge hcut)
  have hl (i) (hi : i ∈ F) : B * t^2 ≤ (Z i - P i)^2 := by
    obtain ⟨his,huZ⟩ := mem_filter.mp hi
    have hd : u/2 ≤ |Z i - P i| :=
      by linarith [abs_sub_abs_le_abs_sub (Z i) (P i), hP i his]
    nlinarith [sq_abs (Z i - P i)]
  have hsum : (F.card : ℝ) * (B*t^2) ≤ (s.card : ℝ) * (B*t^2) * exp (-t) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum hl).trans ((sum_le_sum_of_subset_of_nonneg hf
      (fun i _ _ => sq_nonneg (Z i - P i))).trans hE)
  have hres : (F.card : ℝ) * exp t ≤ s.card := by
    have ht' : 0 < t := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < B*t^2 by positivity)
    rw [exp_neg, ← div_eq_mul_inv] at hsum
    rw [mul_right_comm]
    exact (le_div_iff₀ (exp_pos t)).mp hsum
  exact hres.trans (by nlinarith [exp_pos 3, Nat.cast_nonneg (α := ℝ) s.card])

/-- An exponential tail implies a uniform exponential moment at half the
exponent. Remove a minimum and telescope the square root of the cardinality. -/
theorem exp_sum (ht : Tail s Z c C) (hC : 0 ≤ C) (he : e ⊆ s) :
    (∑ i ∈ e, exp (c/2 * √|Z i|)) ≤ 2 * √(C * s.card * e.card) := by
  classical
  let A := C * s.card
  have ha : 0 ≤ A := by unfold A; positivity
  induction e using Finset.strongInductionOn with
  | _ e ih =>
    rcases e.eq_empty_or_nonempty with he0 | he0
    · simp [he0]
    obtain ⟨i,hi,hmin⟩ := e.exists_min_image (fun j => |Z j|) he0
    let w := exp (c/2 * √|Z i|)
    have hws : w^2 * e.card ≤ A := by
      have hsub : e ⊆ s.filter (fun j => |Z i| ≤ |Z j|) :=
        fun j hj => mem_filter.mpr ⟨he hj, hmin j hj⟩
      have heq : w ^ 2 = exp (c * √|Z i|) := by
        unfold w
        rw [sq, ← exp_add]
        congr 1
        ring
      rw [heq, mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub)
        (exp_pos _).le) (ht _ (abs_nonneg _))
    let m : ℝ := (e.erase i).card
    have hm : 0 ≤ m := by unfold m; positivity
    have hm' : (e.card : ℝ) = m+1 := by
      unfold m
      exact_mod_cast (card_erase_add_one hi).symm
    have hw : 0 < w := exp_pos _
    have hsmall : w^2 ≤ A := by nlinarith [mul_nonneg (sq_nonneg w) hm]
    have hn : w * √(A*(m+1)) ≤ A := by
      rw [hm'] at hws
      have hq : (w * √(A*(m+1)))^2 ≤ A^2 := by
        rw [mul_pow, sq_sqrt (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hws ha]
      nlinarith
    have hn' : w * √(A*m) ≤ A :=
      le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by nlinarith)) hw.le) hn
    have hh : 2 * √(A*m) + w ≤ 2 * √(A*(m+1)) := by
      have hpos : 0 < √(A*(m+1)) := by
        have : 0 < A := by nlinarith
        positivity
      refine le_of_mul_le_mul_right ?_ (show 0 < √(A*m)+√(A*(m+1)) by positivity)
      nlinarith [sq_sqrt (show 0 ≤ A*m by positivity),
        sq_sqrt (show 0 ≤ A*(m+1) by positivity)]
    rw [← sum_erase_add _ _ hi, hm']
    exact le_trans (add_le_add_left (ih (e.erase i) (erase_ssubset hi)
      ((erase_subset i e).trans he)) w) hh

#print axioms tail_of_split
#print axioms exp_sum
end Voros
