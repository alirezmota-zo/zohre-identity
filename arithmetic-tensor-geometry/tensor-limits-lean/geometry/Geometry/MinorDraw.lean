import Geometry.Interpolation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Simultaneous specialization for projected minors in Lemma 12.3. -/
noncomputable section
namespace TensorLimits.Interpolation
open Polynomial Finset Isolation Walsh
open scoped Classical

variable {q h n : ℕ}

/-- The diagonal multiplier D(v) at one tag. -/
def diag (z : Tag q) (v : Fin q → ℤ) : ℚ :=
  ∏ i, if z i then (v i : ℚ) else 1

lemma diag_linear (z : Tag q) : Individual (diag z) 1 := by
  intro u i
  let c := ∏ j ∈ univ.erase i, if z j then (u j : ℚ) else 1
  refine ⟨C c * (if z i then X else 1), (natDegree_C_mul_le ..).trans ?_,?_⟩
  · split <;> simp
  intro x
  rw [diag,← mul_prod_erase _ _ (mem_univ i),Function.update_self,eval_mul,eval_C]
  have he : (∏ j ∈ univ.erase i, if z j then
        (Function.update u i x j : ℚ) else 1) = c := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  split <;> simp [mul_comm]

/-- Projected minor with the chosen rows and columns already restricted.
Repeated or omitted tags are allowed. -/
def projected (s : Finset (Tag q)) (P : Fin h → Tag q → ℚ)
    (V : Tag q → Fin h → ℚ) (v : Fin q → ℤ) : Matrix (Fin h) (Fin h) ℚ :=
  Matrix.of fun i j => ∑ z ∈ s, (P i z * V z j) * diag z v

theorem entry_linear (s : Finset (Tag q)) (P : Fin h → Tag q → ℚ)
    (V : Tag q → Fin h → ℚ) (i j : Fin h) :
    Individual (fun v => projected s P V v i j) 1 := by
  intro u k
  choose p hp he using fun z => diag_linear z u k
  refine ⟨∑ z ∈ s, C (P i z * V z j) * p z,?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_C_mul_le ..).trans (hp z)
  intro x
  rw [eval_finset_sum]
  simp [projected,eval_mul,eval_C,he]

theorem det_degree (M : (Fin q → ℤ) → Matrix (Fin h) (Fin h) ℚ)
    (hm : ∀ i j, Individual (fun v => M v i j) 1) :
    Individual (fun v => (M v).det) h := by
  intro u k
  choose p hp he using fun i j => hm i j u k
  refine ⟨∑ σ : Equiv.Perm (Fin h), C ((Equiv.Perm.sign σ : ℤ) : ℚ) *
      ∏ i, p (σ i) i,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro σ _
    refine le_trans (natDegree_C_mul_le ..) (le_trans (natDegree_prod_le ..) ?_)
    simpa using sum_le_sum (s:=univ) (fun i _ => hp (σ i) i)
  intro x
  simp only [Matrix.det_apply',eval_finset_sum,eval_mul,eval_prod,eval_C,he]

theorem select_minors {ι : Type} [Fintype ι] (hn : 2 ≤ n) (hq : q ≤ n)
    (hs : Fintype.card ι ≤ 2^(n+1)) (order A : ι → ℕ) (hd : ∀ i, order i ≤ n)
    (s : ι → Finset (Tag q)) (P : ∀ i, Fin (order i) → Tag q → ℚ)
    (V : ∀ i, Tag q → Fin (order i) → ℚ)
    (witness : ∀ i, ∃ v, ¬Deep (A i+1) (projected (s i) (P i) (V i) v).det) :
    ∃ w : Draw q (2^(4*n)), ∀ i,
      ¬Deep (A i+1 + 4*n*order i*q) (projected (s i) (P i) (V i) (point w)).det := by
  have hv : Fintype.card ι * (q*n) < 2^(4*n) := by
    have hh : n ≤ 2^n := Nat.lt_two_pow_self.le
    have he := Nat.mul_le_mul hs (Nat.mul_le_mul (hq.trans hh) hh)
    rw [← pow_add,← pow_add] at he
    exact lt_of_le_of_lt he (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega))
  exact simultaneous (fun i v => (projected (s i) (P i) (V i) v).det)
    order (fun i => A i+1) (fun i => det_degree _ (entry_linear _ _ _)) hd witness hv
end TensorLimits.Interpolation
