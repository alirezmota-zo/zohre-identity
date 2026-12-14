import Geometry.ChainBase

/-! # Multiplicities in the shared chain

A balanced disjoint split witnesses a positive term at the next depth.
For the size estimate we charge at most 2q+1 bits per internal vertex
of a full binary tree. -/

noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {q : ℕ}

private lemma balanced_split (z : Tag q) :
    ∃ p ∈ (splits z).filter clean, wt p.1 = wt z / 2 ∧ wt p.2 = wt z - wt z / 2 := by
  let S := univ.filter (fun i => z i = true)
  have hS : wt z = S.card := by simp [S, wt, bval, Finset.sum_boole]
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (s := S) (n := wt z / 2) (by omega)
  let toTag : Finset (Fin q) → Tag q := fun B i => decide (i ∈ B)
  have hwt (B : Finset (Fin q)) : wt (toTag B) = B.card := by simp [wt,bval,toTag]
  refine ⟨(toTag A, toTag (S \ A)), mem_filter.mpr ⟨?_, ?_⟩, (hwt A).trans hcard, ?_⟩
  · refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    by_cases hi : i ∈ A
    · have hz : z i = true := (mem_filter.mp (hA hi)).2
      simp [toTag,hi,hz]
    · simp [toTag,hi,S]
  · intro i hi
    have hi' : i ∈ A := of_decide_eq_true hi
    simp [toTag,hi']
  · exact (hwt _).trans (by rw [card_sdiff_of_subset hA,hcard,←hS])

lemma cTree_pos (f : ℕ) (z : Tag q) (hl : 2^f ≤ 2 * wt z) (hu : wt z ≤ 2^f) :
    0 < cTree f z := by
  induction f generalizing z with
  | zero =>
    simp only [pow_zero] at hl hu
    simp [cTree, show wt z = 1 by omega]
  | succ f ih =>
    rw [cTree]
    by_cases h : f = 0 ∧ wt z = 1
    · rw [if_pos h]; omega
    rw [pow_succ] at hl hu
    obtain ⟨p,hp,h₁,h₂⟩ := balanced_split z
    have ha : 2^f ≤ 2 * wt p.1 := by
      cases f with
      | zero => simp only [pow_zero] at hl ⊢; omega
      | succ f => rw [pow_succ] at hl ⊢; omega
    apply lt_of_lt_of_le _ (Nat.le_add_left ..)
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨p,hp,
      Nat.mul_pos (ih _ ha (by omega)) (ih _ (by omega) (by omega))⟩

private lemma cTree_internal (f : ℕ) (z : Tag q) :
    cTree f z ≤ 2^((2*q+1)*(2^f - 1)) := by
  induction f generalizing z with
  | zero => simp [cTree]; split <;> decide
  | succ f ih =>
    let A := (2*q+1)*(2^f-1)
    have hcard : ((splits z).filter clean).card ≤ 2^(2*q) := by
      simpa [Tag,two_mul,pow_add] using card_le_univ ((splits z).filter clean)
    have hs : (∑ p ∈ (splits z).filter clean, cTree f p.1 * cTree f p.2) ≤
        2^(2*q) * (2^A * 2^A) := by
      have h := sum_le_card_nsmul ((splits z).filter clean)
        (fun p => cTree f p.1 * cTree f p.2) (2^A * 2^A)
        (fun p _ => Nat.mul_le_mul (ih _) (ih _))
      rw [smul_eq_mul] at h
      exact h.trans (Nat.mul_le_mul_right _ hcard)
    have hh : 2^(f+1)-1 = 1+((2^f-1)+(2^f-1)) := by
      have : 0 < (2:ℕ)^f := Nat.pow_pos (by decide)
      rw [pow_succ]; omega
    rw [cTree,hh,mul_add,mul_one,mul_add,pow_add,pow_succ,pow_add]
    change _ + _ ≤ 2^(2*q) * 2 * (2^A * 2^A)
    have hp : 0 < (2:ℕ)^(2*q) * (2^A * 2^A) := by positivity
    rw [mul_right_comm]
    split <;> omega

lemma cTree_bound (f : ℕ) (z : Tag q) : cTree f z ≤ 2^((2*q+1)*2^f) := by
  exact (cTree_internal f z).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end TensorLimits.WalshDecode
