import TensorLimits.Depth
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Linarith

/-! Every ordered square submatrix has a determinant polynomial in the
ambient entries. Repeated row or column indices are harmless. This redundant
index set also covers the order-zero determinant, including for empty matrices. -/
noncomputable section
namespace TensorLimits.RatioMinor

open TensorLimits.Depth

abbrev Index (r s : ℕ) := Σ k : Fin (r+1), (Fin k.val → Fin r) × (Fin k.val → Fin s)

variable {r s : ℕ}

def point (A : Matrix (Fin r) (Fin s) ℚ) (i : Fin r × Fin s) : ℚ := A i.1 i.2

private def monomial {I J : Type} (u : J → I) : List J → Poly I
  | [] => .c 1
  | i :: l => .mul (.v (u i)) (monomial u l)

private theorem monomial_eval {I J : Type} (u : J → I) (z : I → ℚ) (l : List J) :
    (monomial u l).eval z = (l.map (fun i => z (u i))).prod := by
  induction l with
  | nil => simp [monomial, Poly.eval]
  | cons i l ih => simp [monomial, Poly.eval, ih]

private theorem monomial_degree {I J : Type} (u : J → I) (l : List J) :
    (monomial u l).wdeg (fun _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [monomial, Poly.wdeg, ih, Nat.add_comm]

private def combine {I J : Type} (f : J → Poly I) : List J → Poly I
  | [] => .c 0
  | i :: l => .add (f i) (combine f l)

private theorem combine_eval {I J : Type} (f : J → Poly I) (z : I → ℚ) (l : List J) :
    (combine f l).eval z = (l.map (fun i => (f i).eval z)).sum := by
  induction l with
  | nil => simp [combine, Poly.eval]
  | cons i l ih => simp [combine, Poly.eval, ih]

private theorem combine_degree {I J : Type} (f : J → Poly I) (l : List J)
    (hf : ∀ j, (f j).wdeg (fun _ => 1) ≤ r) :
    (combine f l).wdeg (fun _ => 1) ≤ r := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih => exact max_le (hf i) ih

def poly (j : Index r s) : Poly (Fin r × Fin s) :=
  combine (fun σ : Equiv.Perm (Fin j.1.val) =>
    .mul (.c ((Equiv.Perm.sign σ : ℤ) : ℚ))
      (monomial (fun i => (j.2.1 (σ i), j.2.2 i)) Finset.univ.toList))
    Finset.univ.toList

theorem poly_eval (A : Matrix (Fin r) (Fin s) ℚ) (j : Index r s) :
    (poly j).eval (point A) = (A.submatrix j.2.1 j.2.2).det := by
  rw [poly, combine_eval, Finset.sum_map_toList, Matrix.det_apply']
  simp only [Poly.eval, monomial_eval, Finset.prod_map_toList, point, Matrix.submatrix_apply]

theorem poly_degree (j : Index r s) : (poly j).wdeg (fun _ => 1) ≤ r := by
  apply combine_degree
  intro σ
  simp only [Poly.wdeg, monomial_degree, Finset.length_toList, Finset.card_univ,
    Fintype.card_fin, zero_add]
  exact Nat.le_of_lt_succ j.1.isLt

theorem index_card (r s : ℕ) : Fintype.card (Index r s) ≤ 2^((r+s+1)^2) := by
  simp only [Index, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  calc
    _ ≤ ∑ _k : Fin (r+1), 2^((r+s)*r) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ (2^r)^k.val * (2^s)^k.val := Nat.mul_le_mul
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=r)).le _)
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s)).le _)
        _ = 2^((r+s)*k.val) := by rw [← mul_pow, ← pow_add, ← pow_mul]
        _ ≤ 2^((r+s)*r) := Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ k.isLt))
    _ = (r+1)*2^((r+s)*r) := by simp
    _ ≤ 2^(r+1)*2^((r+s)*r) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ ≤ 2^((r+s+1)^2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

end TensorLimits.RatioMinor
