import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counting the possible coefficient vectors

The degree-d squarefree monomials give J binary choices of coefficients.
After taking the rth directional coefficient there are R coordinates, each
in an integer interval of radius J times 2^(p*r). This file proves that
the number of choices strictly exceeds the number of images.
-/

namespace Capacity

private theorem choose_scaled (p b : ℕ) : (b*p).choose p ≤ (4*b)^p := by
  have he : Real.exp 1 ≤ 4 := by
    have h := Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := 1) (by decide)
    norm_num at h
    linarith
  have hf : (p : ℝ)^p / p.factorial ≤ (4 : ℝ)^p := by
    refine (Real.pow_div_factorial_le_exp p (by positivity) p).trans ?_
    have h := Real.exp_nat_mul 1 p
    rw [mul_one] at h
    rw [h]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he p
  have hc := Nat.choose_le_pow_div (α := ℝ) p (b*p)
  rw [Nat.cast_mul, mul_pow, mul_div_assoc] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [← mul_pow, mul_comm (b : ℝ)] at h
  exact_mod_cast h

private theorem slots (L : ℕ) (hL : 1 ≤ L) :
    4 * (1 + 8 * 2^L * L) ≤ 81^L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    simp only [pow_succ]
    have h := Nat.mul_le_mul_left (2^L) hL
    linarith [Nat.zero_le (2^L * L)]

private theorem room (t : ℕ) (ht : 1 ≤ t) :
    2 + 2^t + 8*t*t < 81^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    simp only [pow_succ]
    linarith [Nat.zero_le (2^t), Nat.mul_le_mul_left t ht, Nat.zero_le (t*t)]

private theorem choose_ratio {m d r : ℕ} (hm : m = 4*d) (hd : r ≤ d) :
    3^r * m.choose (d-r) ≤ m.choose d := by
  induction r with
  | zero => simp
  | succ r ih =>
    let j := d - (r+1)
    have hj : j + 1 = d - r := by dsimp [j]; omega
    have hstep : 3 * m.choose j ≤ m.choose (d-r) := by
      rw [← hj]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
      rw [Nat.choose_succ_right_eq]
      calc
        _ = m.choose j * (3 * (j+1)) := by rw [Nat.succ_eq_add_one]; ring
        _ ≤ m.choose j * (m-j) := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ hstep).trans (ih (by omega))

/-- The integer pigeonhole inequality for a degree-a map with p parameters.
Here r is the order of directional coefficient extraction and d is the
total degree of the witness. It suffices to assume m = 4d ≥ 4r. -/
theorem count_lt {m d p a r L : ℕ} (hm : m = 4*d) (hr : r = 8*p*L)
    (hL : 1 ≤ L) (ha : a+1 ≤ 2^L) (hmp : m ≤ 2^p) (hp : 2 ≤ p) (hd : r ≤ d) :
    (1+2*m.choose d*2^(p*r))^(m.choose (d-r)*(p+a*r).choose p) < 2^m.choose d := by
  have hpL : p ≤ p*L := by simpa using Nat.mul_le_mul_left p hL
  have hu : (p+a*r).choose p ≤ 81^(p*L) := by
    rw [show p + a*r = (1 + 8*a*L)*p by rw [hr]; ring]
    refine (choose_scaled p _).trans ?_
    rw [mul_comm p L, pow_mul]
    apply Nat.pow_le_pow_left
    refine le_trans ?_ (slots L hL)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _)
  have ht : 2 + m + p*r < 81^(p*L) := by
    refine lt_of_le_of_lt ?_ (room (p*L) (by omega))
    refine Nat.add_le_add (Nat.add_le_add_left
      (hmp.trans (Nat.pow_le_pow_right (by decide) hpL)) _) ?_
    rw [hr]
    nlinarith [Nat.mul_le_mul_right (8*p*L) hpL]
  have hq : (2 + m + p*r) * (p+a*r).choose p < 3^r := by
    have hg : 0 < (p+a*r).choose p := Nat.choose_pos (by omega)
    calc
      _ < 81^(p*L) * (p+a*r).choose p := Nat.mul_lt_mul_of_pos_right ht hg
      _ ≤ 81^(p*L) * 81^(p*L) := Nat.mul_le_mul_left _ hu
      _ = 3^r := by
        rw [← mul_pow, show 81*81 = 3^8 by decide, ← pow_mul, hr, mul_assoc]
  have hz : 0 < m.choose (d-r) := Nat.choose_pos (by omega)
  have hv : (2 + m + p*r) * (m.choose (d-r) * (p+a*r).choose p) < m.choose d := by
    rw [mul_comm (m.choose (d-r)), ← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right hq hz).trans_le (choose_ratio hm hd)
  have hj : 1 + 2*m.choose d*2^(p*r) ≤ 2^(2+m+p*r) := by
    have hk := Nat.mul_le_mul_right (2^(p*r)) (Nat.mul_le_mul_left 2 (Nat.choose_le_two_pow m d))
    rw [pow_add, pow_add, show (2 : ℕ)^2 = 4 by decide]
    have hn : 1 ≤ 2^m * 2^(p*r) := by rw [← pow_add]; exact Nat.one_le_two_pow
    linarith
  refine lt_of_le_of_lt (Nat.pow_le_pow_left hj _) ?_
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) hv

end Capacity
