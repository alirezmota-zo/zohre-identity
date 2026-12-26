import CircuitWitness
import RowEvaluation

/-!
# Independent rows and the carry of a minimal dependent support
Formal development assisted by Astra (OpenAI Codex).
-/
noncomputable section
namespace Twelve
open Finset

variable {v t A : ℕ} {G : Type} [AddCommGroup G]
variable {Z : Fin v → Word t} {p : Coeff v G × G}

def augmented (z : Word v) : Fin (v+1) → ℕ := Fin.cons 1 (fun j => (z j).toNat)

def rows (Z : Fin v → Word t) : Fin t → Fin (v+1) → ℕ :=
  fun i => augmented (fun j => Z j i)

def carry (Z : Fin v → Word t) (j : Fin (v+1)) : ℕ :=
  (∑ i, rows Z i j) / 2

theorem augmented_eval (z : Word v) (p : Coeff v (ZMod A) × ZMod A) :
    rowEval (augmented z) p = -p.2 + hashWord p.1 z := by
  unfold rowEval augmented hashWord
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_one, one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  cases z i <;> simp

theorem witness_data (hw : witness Z p ≠ 0) :
    (rowSet Z).card = t ∧
    (∃ y ∉ rowSet Z, zeroSet p.1 p.2 (insert y (rowSet Z))) ∧
    (∀ S, zeroSet p.1 p.2 S → t < S.card) := by
  unfold witness at hw
  split at hw
  · rename_i h
    exact h.2
  · exact (hw rfl).elim

theorem witness_hash (hw : witness Z p ≠ 0) (i : Fin t) :
    hashWord p.1 (fun j => Z j i) = p.2 := by
  obtain ⟨_,⟨y,_,hz⟩,_⟩ := witness_data hw
  exact hz.2.1 _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem witness_inj (hw : witness Z p ≠ 0) :
    Function.Injective (fun i j => Z j i) := by
  have hs := (witness_data hw).1
  have hi : Set.InjOn (fun i j => Z j i) (↑(univ : Finset (Fin t)) : Set (Fin t)) :=
    card_image_iff.mp (by simpa [rowSet] using hs)
  exact fun i j h => hi (mem_univ i) (mem_univ j) h

theorem bit_cast (b : Bool) : (b.toNat : ZMod 2) = bit b := by cases b <;> simp [bit]

theorem witness_independent (hw : witness Z p ≠ 0) : IndependentRows (rows Z) := by
  classical
  intro c hc i
  by_contra hi
  let I := univ.filter (fun j => c j ≠ 0)
  let z := fun i j => Z j i
  let S := I.image z
  have hz : Function.Injective z := witness_inj hw
  have he (j) : (if c j ≠ 0 then (1:ZMod 2) else 0) = c j :=
    (by decide : ∀ a : ZMod 2, (if a ≠ 0 then 1 else 0) = a) _
  have hzero : zeroSet p.1 p.2 S := by
    refine ⟨⟨z i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩,?_,?_,?_⟩
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact witness_hash hw j
    · unfold S I
      rw [sum_image hz.injOn, sum_filter]
      simpa only [he,rows,augmented,Fin.cons_zero,Nat.cast_one,mul_one] using hc 0
    · intro j
      unfold S I
      rw [sum_image hz.injOn, sum_filter]
      refine (sum_congr rfl (fun k _ => ?_)).trans (hc j.succ)
      conv_rhs => rw [← he k]
      simp [ite_mul, rows, augmented, bit_cast, z]
  have hmin := (witness_data hw).2.2 S hzero
  have hmax : S.card ≤ t := card_image_le.trans (by simpa using (card_le_univ I))
  exact (not_lt_of_ge hmax) hmin

def extended (Z : Fin v → Word t) : Option (Fin t) → Fin (v+1) → ℕ
  | none => carry Z
  | some i => rows Z i

theorem witness_extended (hw : witness Z p ≠ 0) (hex : columnException Z = 0) :
    IndependentRows (extended Z) := by
  classical
  intro d hd
  have eq (i) : d none * (carry Z i : ZMod 2) +
      (∑ j, d (some j) * (rows Z j i : ZMod 2)) = 0 := by
    simpa only [Fintype.sum_option,extended] using hd i
  have h0 : d none = 0 := by
    by_contra hn
    have h1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hn
    let c : Word t := fun i => decide (d (some i) ≠ 0)
    have he (i) : ((c i).toNat : ZMod 2) = d (some i) :=
      (by decide : ∀ a : ZMod 2, ((decide (a ≠ 0)).toNat : ZMod 2) = a) _
    have hp (j) : checkBit c (Z j) = 1 := by
      unfold checkBit agrees
      apply if_pos
      apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
      rw [Nat.cast_sum]
      simp only [Nat.cast_mul,he]
      have h := eq j.succ
      rw [h1,one_mul] at h
      have hx := (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ h
      simpa only [carry, rows, augmented, Fin.cons_succ, mul_comm] using hx
    have hbad : columnException Z = 1 := by
      unfold columnException
      exact if_pos ⟨c,hp⟩
    exact one_ne_zero (hbad.symm.trans hex)
  intro j
  cases j with
  | none => exact h0
  | some j =>
    apply witness_independent hw (fun i => d (some i)) _ j
    intro i
    simpa only [h0, zero_mul, zero_add] using eq i
 
theorem zero_augmented {S : Finset (Word v)} (hs : zeroSet p.1 p.2 S) (j : Fin (v+1)) :
    (∑ x ∈ S, (augmented x j : ZMod 2)) = 0 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [augmented] using hs.2.2.1
  · simpa [augmented,bit_cast] using hs.2.2.2 i

theorem carry_identity (hw : witness Z p ≠ 0) (y : Word v) (hy : y ∉ rowSet Z)
    (hd : zeroSet p.1 p.2 (insert y (rowSet Z))) (j : Fin (v+1)) :
    (∑ i, rows Z i j) = 2 * carry Z j + augmented y j := by
  have h := zero_augmented (p:=p) hd j
  rw [sum_insert hy,rowSet,sum_image (witness_inj hw).injOn] at h
  change (augmented y j : ZMod 2) + (∑ i, (rows Z i j : ZMod 2)) = 0 at h
  rw [← Nat.cast_sum] at h
  have he := (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ h
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp he
  have hle : augmented y j < 2 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [augmented]
    · simp only [augmented,Fin.cons_succ]
      cases y i <;> decide
  rw [Nat.mod_eq_of_lt hle] at hm
  unfold carry
  omega

theorem witness_eval {p : Coeff v (ZMod A) × ZMod A} (hw : witness Z p ≠ 0) (i : Fin t) :
    rowEval (rows Z i) p = 0 := by
  rw [rows,augmented_eval,witness_hash hw,neg_add_cancel]

theorem witness_carry {p : Coeff v (ZMod A) × ZMod A} (hw : witness Z p ≠ 0) :
    2 * rowEval (carry Z) p = 0 := by
  obtain ⟨_,⟨y,hy,hz⟩,_⟩ := witness_data hw
  have hye : rowEval (augmented y) p = 0 := by
    rw [augmented_eval, hz.2.1 y (mem_insert_self _ _), neg_add_cancel]
  have hsum : ∑ i, rowEval (rows Z i) p = 2 * rowEval (carry Z) p + rowEval (augmented y) p := by
    unfold rowEval
    rw [sum_comm,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,← Nat.cast_sum,carry_identity hw y hy hz j, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, add_mul, mul_assoc]
  simp only [witness_eval hw, sum_const_zero,hye,add_zero] at hsum
  exact hsum.symm

#print axioms augmented_eval
#print axioms witness_data
#print axioms witness_hash
#print axioms witness_inj
#print axioms bit_cast
#print axioms witness_independent
#print axioms witness_extended
#print axioms zero_augmented
#print axioms carry_identity
#print axioms witness_eval
#print axioms witness_carry
end Twelve
end
