import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Numerical estimates for the binary incidence lemma

Ali Reza Motavalli, Independent researcher
For Zohre

The two terms come from the ordinary and exceptional circuit counts.
Only their numerical estimates and the final probability comparison are proved here.
Formal development assisted by Astra (OpenAI Codex).
-/

noncomputable section
namespace Twelve

open Real

variable {v : ℕ} {r A : ℝ}

theorem ordinary_term (hv : 512 ≤ v) (hr : 32 ≤ r) (hu : r ≤ (2*v + 1)/32)
    (hA : 0 < A) (hcard : (2:ℝ)^v = A*r) :
    2 * exp r / A ≤ exp (-(v:ℝ)/2) := by
  have hp : 0 < r := by linarith
  have hn : 512 ≤ (v:ℝ) := by exact_mod_cast hv
  have h₂ : (2:ℝ)/3 ≤ log 2 := by
    have hx := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    norm_num at hx ⊢
    exact hx
  have hh := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg v)
  have h := congrArg log hcard
  rw [log_pow, log_mul hA.ne' hp.ne'] at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) hA.ne', log_mul (by norm_num) (exp_pos r).ne', log_exp, log_exp]
  linarith [log_le_sub_one_of_pos hp, log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem exceptional_term (hv : 512 ≤ v) (hu : r ≤ (2*v + 1)/32) :
    exp (2*r) * (3/4)^v ≤ exp (-3*(v:ℝ)/20) := by
  have hn : 512 ≤ (v:ℝ) := by exact_mod_cast hv
  have h : log ((3:ℝ)/4) ≤ -(2/7) := by
    have hx := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1/3 by norm_num)
    rw [show (3:ℝ)/4 = (1+1/3 : ℝ)⁻¹ by norm_num, log_inv]
    linarith
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow, log_exp]
  linarith

def circuitBound (v : ℕ) (r A : ℝ) : ℝ :=
  2 * exp r / A + exp (2*r) * (3/4)^v

theorem circuit_envelope (hv : 512 ≤ v) (hr : 32 ≤ r) (hu : r ≤ (2*v + 1)/32)
    (hA : 0 < A) (hcard : (2:ℝ)^v = A*r) :
    circuitBound v r A ≤ exp (-(v:ℝ)/8) := by
  have hn : 512 ≤ (v:ℝ) := by exact_mod_cast hv
  have h := (ordinary_term hv hr hu hA hcard).trans
    (exp_le_exp.mpr (show -(v:ℝ)/2 ≤ -3*(v:ℝ)/20 by linarith))
  refine (add_le_add h (exceptional_term hv hu)).trans ?_
  rw [← two_mul]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_exp]
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem combined_failure (hv : 512 ≤ v) (hr : 32 ≤ r) (hu : r ≤ (2*v + 1)/32)
    (hA : 0 < A) (hcard : (2:ℝ)^v = A*r) :
    4/r + circuitBound v r A < 1/2 := by
  have hn : 512 ≤ (v:ℝ) := by exact_mod_cast hv
  have hc := circuit_envelope hv hr hu hA hcard
  have he : 65 ≤ exp ((v:ℝ)/8) := by linarith [add_one_le_exp ((v:ℝ)/8)]
  rw [neg_div, exp_neg, ← one_div] at hc
  have h₁ := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) (by norm_num) he
  have h₂ := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num) (by norm_num) hr
  linarith

#print axioms ordinary_term
#print axioms exceptional_term
#print axioms circuit_envelope
#print axioms combined_failure

end Twelve
end
