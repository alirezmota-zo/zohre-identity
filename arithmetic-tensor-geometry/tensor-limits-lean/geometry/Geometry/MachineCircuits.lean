import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs

/-! # Finite Boolean gate constructions

The set of available predicates represents a register with arbitrary fan-out.
The budget counts gates even when two gates compute the same predicate. -/
noncomputable section
namespace TensorLimits.Machine
open scoped Classical

variable {X ι α β : Type}

inductive Adds {X : Type} : Set (X → Prop) → Set (X → Prop) → ℕ → Prop where
  | refl (L) : Adds L L 0
  | conj {L} {f g : X → Prop} : f ∈ L → g ∈ L → Adds L (insert (fun x => f x ∧ g x) L) 1
  | disj {L} {f g : X → Prop} : f ∈ L → g ∈ L → Adds L (insert (fun x => f x ∨ g x) L) 1
  | neg {L} {f : X → Prop} : f ∈ L → Adds L (insert (fun x => ¬ f x) L) 1
  | trans {L M N r s} : Adds L M r → Adds M N s → Adds L N (r+s)
  | mono {L M r s} : Adds L M r → r ≤ s → Adds L M s

variable {L M N : Set (X → Prop)} {r s : ℕ}

lemma Adds.sub (h : Adds L M r) : L ⊆ M := by
  induction h with
  | refl _ => exact Set.Subset.rfl
  | trans _ _ ih ih' => exact ih.trans ih'
  | mono _ _ ih => exact ih
  | _ => exact Set.subset_insert _ _


/-- Arithmetic gates have rational outputs. Division gates require nonzero
denominators throughout the input domain. -/
inductive Arith {X : Type} : Set (X → ℚ) → Set (X → ℚ) → ℕ → Prop where
  | refl (A) : Arith A A 0
  | const (A) (c : ℚ) : Arith A (insert (fun _ => c) A) 0
  | add {A} {f g : X → ℚ} : f ∈ A → g ∈ A → Arith A (insert (fun x => f x + g x) A) 1
  | sub {A} {f g : X → ℚ} : f ∈ A → g ∈ A → Arith A (insert (fun x => f x - g x) A) 1
  | mul {A} {f g : X → ℚ} : f ∈ A → g ∈ A → Arith A (insert (fun x => f x * g x) A) 1
  | div {A} {f g : X → ℚ} : f ∈ A → g ∈ A → (∀ x, g x ≠ 0) →
      Arith A (insert (fun x => f x / g x) A) 1
  | trans {A B C r s} : Arith A B r → Arith B C s → Arith A C (r+s)
  | mono {A B r s} : Arith A B r → r ≤ s → Arith A B s

def bit (f : X → Prop) (x : X) : ℚ := if f x then 1 else 0

lemma Arith.subset {A B : Set (X → ℚ)} (h : Arith A B r) : A ⊆ B := by
  induction h with
  | refl _ => exact Set.Subset.rfl
  | trans _ _ ih ih' => exact ih.trans ih'
  | mono _ _ ih => exact ih
  | _ => exact Set.subset_insert _ _

lemma Adds.extend (h : Adds L M r) (hl : L ⊆ N) : ∃ U, Adds N U r ∧ M ⊆ U := by
  induction h generalizing N with
  | refl _ => exact ⟨N,.refl _,hl⟩
  | trans _ _ ih ih' =>
    obtain ⟨U,hu,hs⟩ := ih hl
    obtain ⟨V,hv,ht⟩ := ih' hs
    exact ⟨V,hu.trans hv,ht⟩
  | mono _ hr ih =>
    obtain ⟨U,hu,hs⟩ := ih hl
    exact ⟨U,hu.mono hr,hs⟩
  | conj hf hg => exact ⟨_,.conj (hl hf) (hl hg),Set.insert_subset_insert hl⟩
  | disj hf hg => exact ⟨_,.disj (hl hf) (hl hg),Set.insert_subset_insert hl⟩
  | neg hf => exact ⟨_,.neg (hl hf),Set.insert_subset_insert hl⟩

theorem batch [Fintype ι] (F : ι → X → Prop) {L : Set (X → Prop)} {r : ℕ}
    (h : ∀ i, ∃ M, Adds L M r ∧ F i ∈ M) :
    ∃ M, Adds L M (r*Fintype.card ι) ∧ ∀ i, F i ∈ M := by
  suffices aux : ∀ S : Finset ι, ∃ M, Adds L M (r*S.card) ∧ ∀ i ∈ S, F i ∈ M by
    simpa using aux Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨L,by simp [Adds.refl],by simp⟩
  | insert i S hi ih =>
    obtain ⟨N,hn,hf⟩ := ih
    obtain ⟨M,hm,hm'⟩ := h i
    obtain ⟨U,hu,hs⟩ := hm.extend hn.sub
    rw [Finset.card_insert_of_notMem hi,Nat.mul_succ]
    refine ⟨U,hn.trans hu,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hs hm'
    · exact hu.sub (hf j hj)

theorem combine [Fintype ι] (F G : ι → X → Prop) {L : Set (X → Prop)}
    (hf : ∀ i, F i ∈ L) (hg : ∀ i, G i ∈ L) (hz : (fun _ => False) ∈ L) :
    ∃ M, Adds L M (2*Fintype.card ι) ∧ (fun x => ∃ i, F i x ∧ G i x) ∈ M := by
  suffices aux : ∀ S : Finset ι,
      ∃ M, Adds L M (2*S.card) ∧ (fun x => ∃ i ∈ S, F i x ∧ G i x) ∈ M by
    simpa using aux Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨L,by simp [Adds.refl],by simpa using hz⟩
  | insert i S hi ih =>
    obtain ⟨M,hm,hv⟩ := ih
    have hc := Adds.conj (hm.sub (hf i)) (hm.sub (hg i))
    have hd := Adds.disj (Set.mem_insert _ _) (hc.sub hv)
    rw [Finset.card_insert_of_notMem hi,Nat.mul_succ]
    refine ⟨_,hm.trans (hc.trans hd),?_⟩
    simp only [Finset.exists_mem_insert]
    exact Set.mem_insert _ _

theorem table [Fintype α] [Fintype β] (F : X → α) (G : X → β)
    (R : α → β → Prop) {L : Set (X → Prop)}
    (hf : ∀ i, (fun x => F x = i) ∈ L) (hg : ∀ i, (fun x => G x = i) ∈ L)
    (hz : (fun _ => False) ∈ L) :
    ∃ M, Adds L M (2*Fintype.card α*Fintype.card β) ∧ (fun x => R (F x) (G x)) ∈ M := by
  have ha (i : α × β) : (fun x => F x = i.1 ∧ R i.1 i.2) ∈ L := by
    by_cases h : R i.1 i.2
    · simpa [h] using hf i.1
    · simpa [h] using hz
  obtain ⟨M,hm,hv⟩ := combine _ (fun i : α × β => fun x => G x = i.2)
    ha (fun i => hg i.2) hz
  rw [Fintype.card_prod,←Nat.mul_assoc] at hm
  refine ⟨M,hm,?_⟩
  simpa [Prod.exists,and_assoc] using hv

theorem gather [Fintype ι] (F : X → ι → α) (a : ι → α) {L : Set (X → Prop)}
    (hf : ∀ i, (fun x => F x i = a i) ∈ L) (ht : (fun _ => True) ∈ L) :
    ∃ M, Adds L M (Fintype.card ι) ∧ (fun x => F x = a) ∈ M := by
  suffices aux : ∀ S : Finset ι,
      ∃ M, Adds L M S.card ∧ (fun x => ∀ i ∈ S, F x i = a i) ∈ M by
    simpa [funext_iff] using aux Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨L,by simp [Adds.refl],by simpa using ht⟩
  | insert i S hi ih =>
    obtain ⟨M,hm,hv⟩ := ih
    have hc := Adds.conj (hm.sub (hf i)) hv
    rw [Finset.card_insert_of_notMem hi]
    refine ⟨_,hm.trans hc,?_⟩
    simp only [Finset.forall_mem_insert]
    exact Set.mem_insert _ _

/-- AND is a product, NOT subtracts from one, and OR subtracts the product
from the sum. All previous values remain available. -/
theorem Adds.arith {A : Set (X → ℚ)} (h : Adds L M r) (ha : ∀ f ∈ L, bit f ∈ A) :
    ∃ B, Arith A B (3*r) ∧ ∀ f ∈ M, bit f ∈ B := by
  induction h generalizing A with
  | refl _ => exact ⟨A,by simp [Arith.refl],ha⟩
  | trans _ _ ih ih' =>
    obtain ⟨B,hb,hb'⟩ := ih ha
    obtain ⟨C,hc,hc'⟩ := ih' hb'
    rw [Nat.mul_add]
    exact ⟨C,hb.trans hc,hc'⟩
  | mono _ hr ih =>
    obtain ⟨B,hb,hb'⟩ := ih ha
    exact ⟨B,hb.mono (Nat.mul_le_mul_left _ hr),hb'⟩
  | @conj L f g hf hg =>
    have hh := Arith.mul (ha _ hf) (ha _ hg)
    refine ⟨_,hh.mono (by decide),fun k hk => ?_⟩
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · apply Set.mem_insert_iff.mpr
      left
      funext x
      by_cases hf' : f x <;> by_cases hg' : g x <;> simp [bit,hf',hg']
    · exact hh.subset (ha _ hk)
  | @neg L f hf =>
    have hc := Arith.const A 1
    have hh := hc.trans (Arith.sub (Set.mem_insert _ _) (hc.subset (ha _ hf)))
    refine ⟨_,hh.mono (by decide),fun k hk => ?_⟩
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · apply Set.mem_insert_iff.mpr
      left
      funext x
      by_cases hf' : f x <;> simp [bit,hf']
    · exact hh.subset (ha _ hk)
  | @disj L f g hf hg =>
    have hp := Arith.mul (ha _ hf) (ha _ hg)
    have hs := Arith.add (hp.subset (ha _ hf)) (hp.subset (ha _ hg))
    have hh := (hp.trans hs).trans (Arith.sub (Set.mem_insert _ _) (hs.subset (Set.mem_insert _ _)))
    refine ⟨_,hh,fun k hk => ?_⟩
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · apply Set.mem_insert_iff.mpr
      left
      funext x
      by_cases hf' : f x <;> by_cases hg' : g x <;> simp [bit,hf',hg']
    · exact hh.subset (ha _ hk)

end TensorLimits.Machine
