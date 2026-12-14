import Geometry.WalshDecodeReading

/-! Explicit grid and spacing bound for the power construction. -/
namespace TensorLimits.WalshDecode

def overhead (w K : ℤ) := (w*K).natAbs.log2+1

def spacing (n q : ℕ) (w K : ℤ) := depthCost n q + n + overhead w K

theorem spacing_gt (n q : ℕ) (w K : ℤ) :
    depthCost n q < spacing n q w K := by unfold spacing overhead; omega

theorem spacing_ge (n q : ℕ) (w K : ℤ) :
    w*K*2^(depthCost n q+n) ≤ (2:ℤ)^spacing n q w K := by
  have h : w*K ≤ (2:ℤ)^(overhead w K) := by
    apply le_trans (Int.le_natAbs : w*K ≤ ((w*K).natAbs:ℤ))
    unfold overhead
    exact_mod_cast ((Nat.lt_log2_self (n:=(w*K).natAbs)).le)
  rw [spacing,pow_add (2:ℤ) _ (overhead w K),mul_comm ((2:ℤ)^(depthCost n q+n)) ((2:ℤ)^(overhead w K))]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem grid_size {n q a : ℕ} (hn : 0 < n) (ha : a+q=n) (hq : n < 200*2^q)
    (w K : ℤ) :
    spacing n q w K * 2^(a+1) ≤ 400*(7170 + overhead w K) * 2^n * (q+9)^3 := by
  have h1 : q+9 ≤ (q+9)^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < q+9 by omega) (show 1 ≤ 3 by decide)
  have he := Nat.mul_le_mul_left n h1
  have ht : n ≤ n*(q+9)^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have hl := Nat.le_mul_of_pos_right (overhead w K) (show 0 < n*(q+9)^3 by positivity)
  have h : spacing n q w K ≤ (7170+overhead w K)*(n*(q+9)^3) := by
    unfold spacing depthCost
    rw [Nat.add_mul]
    nlinarith only [he,ht,hl]
  apply le_trans (Nat.mul_le_mul_right _ h)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ hq.le)))
  rw [← ha,pow_add,pow_succ]
  exact le_of_eq (by ring)
end TensorLimits.WalshDecode
