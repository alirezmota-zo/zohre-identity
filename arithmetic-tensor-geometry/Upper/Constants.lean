import Discovery.Rate
import Mathlib.Data.Nat.Log

/-!
# Uniform constants for the precision bound

The CRT construction uses one scalar of precision h+1 per summand,
with another d times the bit bound on each product of L moduli.
Here d denotes k−1. The final estimate does not depend on n, q or M.
-/

namespace Discovery.Upper

def safeConstant (d : ℕ) : ℕ := (d+1) + 2*(2*(d+1)+4)*d

def paperConstant (d : ℕ) : ℕ :=
  let C := 5*d^2*(d+1)+d+1
  2*C*(d+1)*(2+Nat.clog 2 C)

/-- The CRT constant is bounded by the constant in §5.1 of the addendum. -/
theorem safe_le_paper (d : ℕ) : safeConstant d ≤ paperConstant d := by
  let C := 5*d^2*(d+1)+d+1
  calc
    safeConstant d ≤ 2*C*(d+1)*2 := by
      dsimp only [safeConstant, C]
      have hd : d ≤ d^2 := by nlinarith
      linarith only [hd, Nat.zero_le (d^2), Nat.zero_le (d^3), Nat.zero_le (d^4)]
    _ ≤ paperConstant d := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- A block size L with LM ≤ 2N gives the required finite upper estimate. -/
theorem schedule_cost {n d q M L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hm : M ≤ 2^n) (hL : L*M ≤ 2*2^n) :
    let h := q+(d+1)*n
    let t := h+q+2
    (h+1+(2*t+1)*L*d)*M ≤ safeConstant d * 2^n * (q+n) := by
  intro h t
  have hdq : 1 ≤ d*q := Nat.mul_le_mul hd hq
  have hh : h+1 ≤ (d+1)*(q+n) := by
    dsimp only [h]
    linarith only [hdq]
  have ht : 2*t+1 ≤ (2*(d+1)+4)*(q+n) := by
    dsimp only [t, h]
    linarith only [hdq, hq, hn]
  calc
    _ = (h+1)*M + (2*t+1)*(L*M)*d := by ring
    _ ≤ (d+1)*(q+n)*2^n + (2*(d+1)+4)*(q+n)*(2*2^n)*d :=
      Nat.add_le_add (Nat.mul_le_mul hh hm)
        (Nat.mul_le_mul_right d (Nat.mul_le_mul ht hL))
    _ = safeConstant d * 2^n * (q+n) := by unfold safeConstant; ring

end Discovery.Upper
