import Std

/-! Remove a fixed prefactor by taking powers. The argument has an
explicit finite witness and uses only natural number arithmetic. -/
namespace TensorLimits.MaskGrowth

private theorem gap {c n : Nat} (h : c < n) (j : Nat) :
    (j+1)*c^j ≤ n^(j+1) := by
  induction j with
  | zero => simpa using (show 1 ≤ n by omega)
  | succ j ih =>
    calc
      _ = ((j+1)*c^j)*c + c^(j+1) := by
        rw [Nat.succ_mul, Nat.pow_succ c, Nat.mul_assoc]
      _ ≤ n^(j+1)*c + n^(j+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right c ih) (Nat.pow_le_pow_left (Nat.le_of_lt h) _)
      _ = n^(j+1)*(c+1) := (Nat.mul_succ _ _).symm
      _ ≤ n^(j+1)*n := Nat.mul_le_mul_left _ h
      _ = _ := (Nat.pow_succ _ _).symm

theorem strip {n Q s : Nat} (h : ∀ j : Nat, n^j ≤ (Q*3^j)^s) : n ≤ 3^s := by
  apply Nat.le_of_not_lt
  intro hn
  let j := Q^s * 3^s
  have e := Nat.le_trans (gap hn j) (h (j+1))
  rw [Nat.mul_pow,← Nat.pow_mul 3 (j+1) s, Nat.mul_comm (j+1) s, Nat.pow_mul 3 s (j+1),
      Nat.pow_succ (3^s), Nat.mul_comm ((3^s)^j), ← Nat.mul_assoc] at e
  have hp : 0 < (3^s)^j := Nat.pow_pos (Nat.pow_pos (by decide))
  exact Nat.not_succ_le_self j (Nat.le_of_mul_le_mul_right e hp)

end TensorLimits.MaskGrowth
