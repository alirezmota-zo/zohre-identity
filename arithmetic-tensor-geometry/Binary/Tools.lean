import Binary.Model

/-!
# Precision for arbitrary alphabet sizes

Only the upper bound N ≤ 2^n on the number of labels is used for
the energy estimate. The expense of the blocks is proportional to N.
-/

namespace Discovery.Binary
open ArithmeticBlock Upper

/-- Ceiling division by M for a positive number of products. -/
def blockLength (N M : ℕ) := (N-1)/M + 1

/-- The exact number of fractional bits used in this construction. -/
def precision (N n d q M : ℕ) : ℕ :=
  let h := q + (d+1)*n
  let t := h + q + 2
  h + 1 + (2*t+1)*blockLength N M*d

theorem block_bounds {N M : ℕ} (hm : 1 ≤ M) (hm' : M ≤ N) :
    N ≤ M * blockLength N M ∧ blockLength N M * M ≤ 2*N ∧
    blockLength N M ≤ N := by
  have hp : 0 < N := lt_of_lt_of_le hm hm'
  have hr := Nat.mod_lt (N-1) hm
  have hdiv := Nat.mod_add_div (N-1) M
  have hs := Nat.div_le_self (N-1) M
  unfold blockLength
  rw [mul_comm _ M, Nat.mul_add, mul_one]
  omega

/-- A block size L with LM ≤ 2N gives the required finite upper estimate. -/
theorem schedule_cost {N n d q M L : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hm : M ≤ N) (hL : L*M ≤ 2*N) :
    let h := q+(d+1)*n
    let t := h+q+2
    (h+1+(2*t+1)*L*d)*M ≤ safeConstant d * N * (q+n) := by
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
    _ ≤ (d+1)*(q+n)*N + (2*(d+1)+4)*(q+n)*(2*N)*d :=
      Nat.add_le_add (Nat.mul_le_mul hh hm)
        (Nat.mul_le_mul_right d (Nat.mul_le_mul ht hL))
    _ = safeConstant d * N * (q+n) := by unfold safeConstant; ring

/-- The pointwise tolerance already gives the stated squared error. -/
theorem energy {N n d q : ℕ} (hN : N ≤ 2^n) (E : (Fin d → Fin N) → Fin N → ℚ)
    (he : ∀ x y, |E x y| ≤ ((2 : ℚ)^(q+(d+1)*n))⁻¹) :
    (∑ x, ∑ y, E x y ^ 2) * (2 : ℚ)^((d+2)*n) ≤ (N:ℚ) := by
  simpa only [Fintype.card_fin] using
    relative_error_sq (n := n) E he (by simpa only [Fintype.card_fin] using hN) (by omega)

end Discovery.Binary
