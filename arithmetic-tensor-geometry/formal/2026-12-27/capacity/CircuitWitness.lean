import CarryCount
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max

/-!
# Ordered witnesses to a dependent binary residue

Ali Reza Motavalli, Independent researcher
For Zohre

A nonzero relation gives a smallest nonempty zero-sum subset of the
augmented words in one residue. Deleting one word leaves at least two
rows, each ordering of which is a distinct witness.
Formal development assisted by Astra (OpenAI Codex).
-/

noncomputable section
namespace Twelve
open Finset

variable {v t : ℕ} {G : Type} [AddCommGroup G]

def zeroSet (h : Coeff v G) (g : G) (S : Finset (Word v)) : Prop :=
  S.Nonempty ∧ (∀ z ∈ S, hashWord h z = g) ∧
    (∑ _z ∈ S, (1 : ZMod 2)) = 0 ∧ ∀ i, ∑ z ∈ S, bit (z i) = 0

theorem zero_support (h : Coeff v G) (g : G) (hd : Dependent h g) :
    ∃ S, zeroSet h g S := by
  classical
  obtain ⟨c,hc,hs,h₀,hb⟩ := hd
  let S := univ.filter fun z => c z ≠ 0
  have he (z) : (if c z ≠ 0 then (1 : ZMod 2) else 0) = c z :=
    (by decide : ∀ a : ZMod 2, (if a ≠ 0 then 1 else 0) = a) _
  refine ⟨S,?_,fun z hz => hs z (mem_filter.mp hz).2,?_,?_⟩
  · obtain ⟨z,hz⟩ := Function.ne_iff.mp hc
    exact ⟨z,mem_filter.mpr ⟨mem_univ z,hz⟩⟩
  · unfold S
    rw [sum_filter]
    simpa only [he] using h₀
  · intro i
    unfold S
    rw [sum_filter]
    refine (sum_congr rfl (fun z _ => ?_)).trans (hb i)
    conv_rhs => rw [← he z]
    simp [ite_mul]

theorem zero_card (h : Coeff v G) (g : G) {S : Finset (Word v)} (hz : zeroSet h g S) :
    3 ≤ S.card := by
  obtain ⟨hn,_,h₀,hb⟩ := hz
  have hp := card_pos.mpr hn
  by_contra! hs
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h₁|h₂
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h₁
    simp at h₀
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h₂
    apply hxy
    funext i
    have he : bit (x i) + bit (y i) = 0 := by simpa [hxy] using hb i
    exact (by decide : ∀ a b : Bool, bit a + bit b = 0 → a = b) _ _ he

def rowSet (Z : Fin v → Word t) : Finset (Word v) :=
  univ.image (fun i : Fin t => fun j => Z j i)

def witness (Z : Fin v → Word t) (p : Coeff v G × G) : ℝ := by
  classical
  exact if 2 ≤ t ∧ (rowSet Z).card = t ∧
    (∃ y ∉ rowSet Z, zeroSet p.1 p.2 (insert y (rowSet Z))) ∧
    (∀ S, zeroSet p.1 p.2 S → t < S.card) then 1 else 0

theorem witness_nonneg (Z : Fin v → Word t) (p : Coeff v G × G) :
    0 ≤ witness Z p := by unfold witness; split <;> norm_num

theorem ordered_witnesses (p : Coeff v G × G) (hd : Dependent p.1 p.2) :
    ∃ t ∈ range (Fintype.card (Word v)),
      (Nat.factorial t : ℝ) ≤ ∑ Z : Fin v → Word t, witness Z p := by
  classical
  let F := univ.filter (zeroSet p.1 p.2)
  obtain ⟨T,hT⟩ := zero_support _ _ hd
  obtain ⟨S,hS,small⟩ := exists_min_image F Finset.card
    (show F.Nonempty from ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩)
  have hz := (mem_filter.mp hS).2
  obtain ⟨y,hy⟩ := hz.1
  let U := S.erase y
  let t := U.card
  have ht : t = S.card-1 := card_erase_of_mem hy
  have hs := zero_card _ _ hz
  have hm := card_le_univ S
  refine ⟨t,mem_range.mpr (by omega),?_⟩
  let e : Fin t ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let arr := fun (σ : Equiv.Perm (Fin t)) (j : Fin v) (i : Fin t) => (e (σ i)).val j
  have hinj : Function.Injective arr := by
    intro σ τ he
    apply Equiv.ext
    intro i
    apply e.injective
    apply Subtype.ext
    funext j
    exact congrFun (congrFun he j) i
  have hrow (σ) : rowSet (arr σ) = U := by
    ext z
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e (σ i)).property
    · intro h
      refine mem_image.mpr ⟨σ.symm (e.symm ⟨z,h⟩), mem_univ _, ?_⟩
      simp [arr]
  have hgood (σ) : witness (arr σ) p = 1 := by
    unfold witness
    apply if_pos
    rw [hrow]
    refine ⟨by omega,rfl,⟨y,notMem_erase y S,?_⟩,?_⟩
    · simpa [U,insert_erase hy] using hz
    · intro V hV
      have hmin := small V (mem_filter.mpr ⟨mem_univ _,hV⟩)
      omega
  let E := univ.image arr
  have hsub : (∑ Z ∈ E, witness Z p) ≤ ∑ Z, witness Z p :=
    sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun z _ _ => witness_nonneg z p)
  apply le_trans _ hsub
  unfold E
  rw [sum_image hinj.injOn]
  simp [hgood,Fintype.card_perm]

#print axioms zero_support
#print axioms zero_card
#print axioms witness_nonneg
#print axioms ordered_witnesses
end Twelve
end
