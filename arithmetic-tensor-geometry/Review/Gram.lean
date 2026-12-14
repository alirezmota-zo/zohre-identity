import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-!
# Hadamard's inequality for rational matrices

Subtract the projection onto the first row from all other rows. This
operation preserves the Gram determinant and shortens each remaining row.
Induction on the number of rows proves the bound without square roots.
-/

namespace Discovery.Review
open Matrix Finset

private theorem first_row_det {r : ℕ} (A : Matrix (Fin (r+1)) (Fin (r+1)) ℚ)
    (ha : ∀ i : Fin r, A 0 i.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [ha]

private theorem gram_rows {r m : ℕ} (X : Matrix (Fin r) (Fin m) ℚ) :
    (X * X.transpose).det ≤ ∏ i, ∑ j, X i j ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ]
    let a := ∑ j, X 0 j ^ 2
    have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
    by_cases hz : a = 0
    · have hrow : ∀ j, X 0 j = 0 := by
        intro j
        have h := single_le_sum (f := fun l => X 0 l ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ j)
        change X 0 j ^ 2 ≤ a at h
        nlinarith
      rw [det_eq_zero_of_row_eq_zero 0 (by intro j; simp [Matrix.mul_apply, hrow])]
      exact mul_nonneg ha (prod_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    let c := fun i : Fin r => (∑ j, X 0 j * X i.succ j) / a
    let T : Matrix (Fin (r+1)) (Fin (r+1)) ℚ :=
      Matrix.of fun i j => Fin.cases (if j = 0 then 1 else 0)
        (fun k => if j = 0 then -c k else if j = k.succ then 1 else 0) i
    have hT : T.det = 1 := by
      have ht : T.submatrix Fin.succ Fin.succ = 1 := by
        ext i j
        simp [T, Matrix.one_apply, eq_comm]
      rw [first_row_det _ (by intro i; simp [T]), ht, det_one]
      simp [T]
    let Y := T * X
    have hY₀ : ∀ j, Y 0 j = X 0 j := by
      intro j
      simp [Y, Matrix.mul_apply, T]
    have hY : ∀ (i : Fin r) j, Y i.succ j = X i.succ j - c i * X 0 j := by
      intro i j
      simp [Y, Matrix.mul_apply, T, Fin.sum_univ_succ]
      ring
    have horth : ∀ i : Fin r, ∑ j, X 0 j * Y i.succ j = 0 := by
      intro i
      simp_rw [hY, mul_sub, show ∀ j, X 0 j * (c i * X 0 j) = c i * X 0 j ^ 2 by
        intro j; ring]
      rw [sum_sub_distrib, ← Finset.mul_sum]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hz).symm
    have hshort : ∀ i : Fin r, (∑ j, Y i.succ j ^ 2) ≤ ∑ j, X i.succ j ^ 2 := by
      intro i
      have h : ∀ j, X i.succ j ^ 2 =
          Y i.succ j ^ 2 + 2 * c i * (X 0 j * Y i.succ j) + c i ^ 2 * X 0 j ^ 2 := by
        intro j
        rw [hY]
        ring
      simp_rw [h, sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ha)
    have hsame : (Y * Y.transpose).det = (X * X.transpose).det := by
      unfold Y
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X,
        det_mul, det_mul, det_transpose, hT, one_mul, mul_one]
    let B := Y.submatrix Fin.succ id
    have htail : (Y * Y.transpose).submatrix Fin.succ Fin.succ = B * B.transpose := by
      ext i j
      simp [Matrix.mul_apply, B]
    have horth' : ∀ i : Fin r, (Y * Y.transpose) 0 i.succ = 0 := by
      intro i
      simpa only [Matrix.mul_apply, transpose_apply, hY₀] using horth i
    have norm0 : (Y * Y.transpose) 0 0 = a := by
      simp [Matrix.mul_apply, hY₀, a, sq]
    rw [← hsame, first_row_det _ horth', htail, norm0]
    apply mul_le_mul_of_nonneg_left _ ha
    apply (ih B).trans
    exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) fun i _ => hshort i

/-- Squared Hadamard determinant bound, with exact rational arithmetic. -/
theorem gram_bound {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, A i j ^ 2 := by
  simpa only [det_mul, det_transpose, sq] using gram_rows A

end Discovery.Review
