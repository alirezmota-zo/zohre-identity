import RowEvaluation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Full binary row rank gives exact uniformity modulo every power of two.
We solve over the integers one bit at a time and count by translation. -/
namespace Twelve
open Finset

variable {J : Type} [Fintype J] {v a : ℕ} {X : J → Fin (v+1) → ℕ}

theorem IndependentRows.solve_bit (hx : IndependentRows X) (y : J → ℤ) :
    ∃ x : Fin (v+1) → ℤ, ∀ i, (2:ℤ) ∣ y i - ∑ j, (X i j:ℤ) * x j := by
  let M : Matrix J (Fin (v+1)) (ZMod 2) := Matrix.of fun i j => (X i j : ZMod 2)
  have hi : LinearIndependent (ZMod 2) M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply hx c
    intro j
    simpa only [sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, M,
      Matrix.of_apply] using congrFun hc j
  have hs : Function.Surjective M.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact hi.rank_matrix
  obtain ⟨z,hz⟩ := hs (fun i => (y i:ZMod 2))
  refine ⟨fun j => (z j).val, ?_⟩
  intro i
  have he : ∑ j, (X i j : ZMod 2)*z j = (y i:ZMod 2) := by
    simpa [M, Matrix.mulVec, dotProduct] using congrFun hz i
  have hz' : ((y i - ∑ j, (X i j:ℤ) * (z j).val : ℤ) : ZMod 2) = 0 := by
    simp [he]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz'

theorem IndependentRows.solve_power (hx : IndependentRows X) (a : ℕ) (y : J → ℤ) :
    ∃ x : Fin (v+1) → ℤ, ∀ i, (2:ℤ)^a ∣ y i - ∑ j, (X i j:ℤ) * x j := by
  induction a generalizing y with
  | zero => exact ⟨0,fun i => by simp⟩
  | succ a ih =>
    obtain ⟨x,hx'⟩ := hx.solve_bit y
    choose r hr using hx'
    obtain ⟨z,hz⟩ := ih r
    refine ⟨fun j => x j + 2*z j,?_⟩
    intro i
    obtain ⟨t,ht⟩ := hz i
    refine ⟨t,?_⟩
    have hh (j) : (X i j:ℤ) * (x j + 2*z j) =
        X i j * x j + 2 * ((X i j:ℤ) * z j) := by ring
    simp_rw [hh]
    rw [sum_add_distrib, ← mul_sum, ← sub_sub, hr, ← mul_sub, ht, pow_succ']
    ring

theorem IndependentRows.solve (hx : IndependentRows X) (y : J → ZMod (2^a)) :
    ∃ p : Coeff v (ZMod (2^a)) × ZMod (2^a), ∀ i, rowEval (X i) p = y i := by
  obtain ⟨x,hx'⟩ := hx.solve_power a (fun i => (y i).val)
  let u : Fin (v+1) → ZMod (2^a) := fun j => x j
  refine ⟨(Fin.tail u, -u 0),?_⟩
  intro i
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ((y i).val -
    ∑ j, (X i j:ℤ)*x j) (2^a)).mpr (by simpa using hx' i)
  unfold rowEval
  dsimp only
  rw [neg_neg,Fin.cons_self_tail]
  symm
  simpa [u,sub_eq_zero] using he

theorem rowEval_add {A : ℕ} (x : Fin (v+1) → ℕ)
    (p q : Coeff v (ZMod A) × ZMod A) :
    rowEval x (p+q) = rowEval x p + rowEval x q := by
  unfold rowEval
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_add]
  congr 1
  cases j using Fin.cases <;> simp [add_comm]

theorem IndependentRows.uniform [DecidableEq J] (hx : IndependentRows X) (y : J → ZMod (2^a)) :
    (Fintype.card (ZMod (2^a)):ℝ)^Fintype.card J *
      (∑ p : Coeff v (ZMod (2^a)) × ZMod (2^a),
        if (fun i => rowEval (X i) p) = y then (1:ℝ) else 0) =
      (Fintype.card (Coeff v (ZMod (2^a))) : ℝ) * Fintype.card (ZMod (2^a)) := by
  let P := Coeff v (ZMod (2^a)) × ZMod (2^a)
  let V := J → ZMod (2^a)
  let E : P → V := fun p i => rowEval (X i) p
  let num : V → ℝ := fun z => ∑ p : P, if E p = z then (1:ℝ) else 0
  have same (z : V) : num z = num y := by
    obtain ⟨u,hu⟩ := hx.solve (z-y)
    let e : Equiv.Perm P := ⟨fun p => p+u,fun p => p-u,fun p => add_sub_cancel_right p u,
      fun p => sub_add_cancel p u⟩
    have he (p : P) : E (e p) = E p + (z-y) := by
      funext i
      exact (rowEval_add _ p u).trans (congrArg (rowEval (X i) p + ·) (hu i))
    unfold num
    rw [← Equiv.sum_comp e (fun p => if E p = z then (1:ℝ) else 0)]
    apply sum_congr rfl
    intro p _
    have iff' : E (e p) = z ↔ E p = y := by
      rw [he, ← add_sub_assoc, sub_eq_iff_eq_add, add_comm z y, add_left_inj]
    simp only [iff']
  calc
    _ = ∑ _z : V, num y := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      simp only [V, Fintype.card_fun, Nat.cast_pow]
      rfl
    _ = ∑ z : V, num z := sum_congr rfl fun z _ => (same z).symm
    _ = _ := by
      unfold num
      rw [sum_comm]
      simp [P]

#print axioms IndependentRows.solve_bit
#print axioms IndependentRows.solve_power
#print axioms IndependentRows.solve
#print axioms rowEval_add
#print axioms IndependentRows.uniform
end Twelve
