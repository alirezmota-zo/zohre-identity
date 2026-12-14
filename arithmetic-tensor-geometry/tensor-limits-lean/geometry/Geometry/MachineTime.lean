import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-! # Numerical consequences of the multitape simulation

For n-bit inputs the integer power 2^(n/2) uses the floor of n/2.
The square of this quantity is at least half the table size.
-/

namespace TensorLimits.Machine
open Filter

lemma half_scale (n : ℕ) : 2^n ≤ 2 * (2^(n/2))^2 := by
  rw [← Nat.pow_mul,← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma time_bound {n t s A C : ℕ} (hn : 2 ≤ n) (ht : n ≤ t)
    (hl : 2^(n/2) ≤ A*s) (hu : s ≤ C*t*(t.log2+1)) :
    2^(n/2) ≤ (2*A*C+1)*n*t := by
  by_cases h : t ≤ 2^n
  · have hlog : t.log2 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (by omega)).trans h)
    calc
      _ ≤ A*(C*t*(t.log2+1)) := hl.trans (Nat.mul_le_mul_left _ hu)
      _ ≤ A*(C*t*(2*n)) := Nat.mul_le_mul_left A (Nat.mul_le_mul_left _ (by omega))
      _ = 2*A*C*n*t := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self n 2)).trans
      ((le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ (by positivity)))

lemma power_dominates (d A : ℕ) : ∀ᶠ n : ℕ in atTop, A*n^d < 2^(n/2) := by
  let M := 2*A^2+1
  have hp : 0 < (M:ℝ) := by unfold M; positivity
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt (d*2) (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (one_div_pos.mpr hp))
  filter_upwards [hh] with n hn
  change (n:ℝ)^(d*2)/2^n < 1/M at hn
  have h : M*n^(d*2) < 2^n := by
    rw [div_lt_div_iff₀ (by positivity) hp,one_mul,mul_comm] at hn
    exact_mod_cast hn
  have h' : 2 * (A*n^d)^2 < 2 * (2^(n/2))^2 := by
    apply lt_of_lt_of_le _ (half_scale n)
    rw [mul_pow,←Nat.pow_mul,←Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold M; omega)) h
  exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (Nat.lt_of_mul_lt_mul_left h')

theorem excludes_polynomial (d B A C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t s : ℕ, n ≤ t → 2^(n/2) ≤ A*s → s ≤ C*t*(t.log2+1) →
      B*n^d < t := by
  filter_upwards [power_dominates (d+1) ((2*A*C+1)*B),eventually_ge_atTop 2] with n hp hn t s ht hl hu
  by_contra! hh
  have h := (time_bound hn ht hl hu).trans (Nat.mul_le_mul_left _ hh)
  exact hp.not_ge (h.trans_eq (by ring))

end TensorLimits.Machine
