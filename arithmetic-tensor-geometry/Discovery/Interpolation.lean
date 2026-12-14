import Discovery.Transfer
import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Interpolation for direct-sum descent

A number field with a given power basis suffices. Interpolation, the degree
inequality and the testing functional are constructed explicitly.
-/

namespace Discovery.Interpolation
open Polynomial Finset Module Transfer Copies
open scoped Classical
noncomputable section
variable {L : ℕ} {V A K : Type} [Fintype V] [Field K] [Algebra ℚ K]

def node (i : Fin L) : ℚ := i.val

def lagrange (i : Fin L) : ℚ[X] :=
  ∏ j ∈ univ.erase i, (X - C (node j)) * C ((node i - node j)⁻¹)

theorem degree_bound (i : Fin L) : (lagrange i).natDegree ≤ L-1 := by
  unfold lagrange
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ univ.erase i, 1 := by
      apply sum_le_sum
      intro j _
      exact natDegree_mul_le.trans (by simp)
    _ = L-1 := by simp

theorem evaluate (i j : Fin L) : aeval (node j) (lagrange i) = if i = j then 1 else 0 := by
  unfold lagrange
  rw [_root_.map_prod]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    refine prod_eq_one fun t ht => ?_
    have hn : node i - node t ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      apply (mem_erase.mp ht).1
      exact Fin.ext (by unfold node at he; exact_mod_cast he.symm)
    simp [hn]
  · rw [if_neg h]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩) (by simp)

def atNode (B : PowerBasis ℚ K) (a : ℚ) : K →ₗ[ℚ] ℚ :=
  B.basis.constr ℚ (fun i => a ^ i.val)

theorem short_polynomial (B : PowerBasis ℚ K) (a : ℚ)
    (p : ℚ[X]) (hp : p.natDegree < B.dim) :
    atNode B a (aeval B.gen p) = aeval a p := by
  unfold atNode
  rw [aeval_eq_sum_range' hp, aeval_eq_sum_range' hp, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hm := mem_range.mp hi
  rw [map_smul]
  have he : B.gen ^ i = B.basis ⟨i,hm⟩ := by simp
  rw [he, Basis.constr_basis]

theorem test (B : PowerBasis ℚ K) [Nonempty V] (h : Fintype.card V * (L-1) < B.dim) :
    Interpolates V (fun i : Fin L => aeval B.gen (lagrange i))
      (∑ j : Fin L, atNode B (node j)) := by
  intro t
  have hdeg : (∏ v, lagrange (t v)).natDegree < B.dim := by
    apply lt_of_le_of_lt (natDegree_prod_le _ _)
    refine lt_of_le_of_lt (sum_le_sum (fun v _ => degree_bound (t v))) ?_
    simpa using h
  rw [← _root_.map_prod, LinearMap.sum_apply]
  simp_rw [short_polynomial B _ _ hdeg, _root_.map_prod, evaluate]
  let u := Classical.arbitrary V
  rw [sum_eq_single (t u)]
  · by_cases ht : same t
    · rw [if_pos ht]
      exact prod_eq_one (fun v _ => if_pos (ht v u))
    · rw [if_neg ht]
      have : ∃ v, t v ≠ t u := by
        by_contra! eq
        exact ht (fun v w => (eq v).trans (eq w).symm)
      obtain ⟨v,hv⟩ := this
      exact prod_eq_zero (mem_univ v) (if_neg hv)
  · intro j _ hj
    exact prod_eq_zero (mem_univ u) (if_neg hj.symm)
  · simp

/-- The remaining descent input is purely algebraic. The argument only
needs the existence of a decomposition of the same length in a simple
finite extension of the rationals. -/
def Specialize (Z : (V → A) → ℚ) : Prop :=
  ∀ (I : Type) [Fintype I], Decomp I (fun x => (Z x : ℂ)) →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K), Nonempty (PowerBasis ℚ K) ∧
      Nonempty (Decomp I (fun x => algebraMap ℚ K (Z x)))

theorem field_input [Nonempty V] {Z : (V → A) → ℚ} (h : Specialize Z) : FieldInput Z := by
  intro I i T
  obtain ⟨K,hf,ha,⟨B⟩,d⟩ := h I T
  let k := Fintype.card V
  let L := (B.dim-1)/k + 1
  have hk : 0 < k := Fintype.card_pos
  have hp := B.dim_pos
  have hu : B.dim ≤ k*L := by
    have := Nat.lt_mul_div_succ (B.dim-1) hk
    exact Nat.le_of_pred_lt this
  have hl : k*(L-1) < B.dim := by
    unfold L
    rw [Nat.add_sub_cancel]
    exact (Nat.mul_div_le _ _).trans_lt (by omega)
  exact ⟨K,hf,ha,B.dim,L,hp,hu,d,⟨B.basis⟩,_,_,test B hl⟩

/-- The two remaining matrix estimates on the size and logarithmic
magnitude of a nonzero minor imply the induction base. -/
def MinorInput : Prop := ∀ N b q r, 0 < q → Realized 2 N b q r →
  ∃ s : ℕ, (100^4-1)*N ≤ 100^4*s ∧ (r ≤ s → 2*q*s ≤ s+2*(b+q)*r)

theorem matrix_input (minor : MinorInput) : MatrixInput := by
  intro N b q r hq h
  obtain ⟨s,hs,hm⟩ := minor N b q r hq h
  exact Contraction.matrix_bound hq hs hm

end
end Discovery.Interpolation
