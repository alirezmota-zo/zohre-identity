import FiniteCover
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Twelve
open Real

/-- The finite numerical union estimate at the parameters of the corollary. -/
theorem twelve_bound {v : ℕ} {r : ℝ} (hv : 512 ≤ v) (hr : 32 ≤ r) :
    (2:ℝ)^v * ((1+1/r)*exp (-(v:ℝ)/8))^6 < 1 := by
  have hx : (2:ℝ) ≤ exp (59/80) := by
    have hi := pow_le_pow_left₀ (show (0:ℝ) ≤ 59/640+1 by norm_num)
      (add_one_le_exp (59/640)) 8
    rw [← exp_nat_mul, show ((8:ℕ):ℝ) * (59/640) = 59/80 by norm_num] at hi
    exact le_trans (by norm_num) hi
  have hr' : 1 ≤ r := by linarith
  have he : 1+1/r ≤ exp 1 := by
    have h := one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num) hr'
    linarith [add_one_le_exp 1]
  have hp : 0 < r := by linarith
  apply lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by norm_num) hx v)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he (exp_pos (-(v:ℝ)/8)).le) 6)
    (by positivity) (by positivity))
  rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_lt_one_iff]
  have hv' : 512 ≤ (v:ℝ) := by exact_mod_cast hv
  push_cast
  linarith

theorem word_cover {O W G : Type} [Fintype O] [Nonempty O] [Fintype W]
    [Fintype G] [DecidableEq G] [Nonempty G]
    (a : O → W → G) (bad : O → G → Bool)
    {r : ℝ} {v : ℕ} (hv : 512 ≤ v) (hr : 32 ≤ r)
    (hw : Fintype.card W = 2^v)
    (card : (Fintype.card W:ℝ) = Fintype.card G * r)
    (uniform : ∀ z z', (∑ o, ind (bad o (a o z))) = ∑ o, ind (bad o (a o z')))
    (second : (∑ p : O × G, (fibre a p.1 p.2)^2) ≤
      (Fintype.card O:ℝ) * Fintype.card G * (r^2+r))
    (mass : (∑ p : O × G, ind (bad p.1 p.2)) ≤
      (Fintype.card O:ℝ) * Fintype.card G * exp (-(v:ℝ)/8)) :
    ∃ h : Fin 12 → O, ∀ z, ∃ l, bad (h l) (a (h l) z) = false := by
  apply avoid (fun o z => bad o (a o z))
    (size_bias a bad (by linarith) card uniform second mass)
  rw [hw, Nat.cast_pow, Nat.cast_ofNat]
  exact twelve_bound hv hr

#print axioms twelve_bound
#print axioms word_cover
end Twelve
