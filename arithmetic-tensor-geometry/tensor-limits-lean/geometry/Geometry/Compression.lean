import Geometry.Weights
import TensorLimits.Signatures
import Mathlib.Data.Set.Card

/-! Lemma 9.2, with rational parameters and arbitrary finite output sets.
The sample may range over an infinite domain. -/
namespace TensorLimits.Weights
open TensorLimits.Signatures
open scoped Classical
open Real
noncomputable section
variable {I X A : Type} [Fintype I] {K : I → ℝ}
    {u : X → I → ℚ} {P : A → X → ℚ} {f : A → X → Bool}

def allIndices (I : Type) [Fintype I] : List I := Finset.univ.toList

theorem rules (K : I → ℝ) : WeightRules (allowed K) where
  unit := empty K
  mul := add
  mono h hle := h.trans (Nat.cast_le.mpr hle)

theorem sample_bound (hk : ∀ i, 1 ≤ K i) (s : List X) (cs : List A)
    (hp : ∀ a, Weighted (allowed K) (allIndices I) u 1 (P a))
    (ha : ∀ a, ∀ x ∈ s, Parity (P a x) (if f a x then 1 else 0))
    (hd : (s.map (word f cs)).Nodup) (hh : 1 ≤ s.length) :
    Real.log s.length ≤ 2 * ∑ i, Real.log (12*K i) := by
  apply compression hk hh
  let v := s.length.log2 + 1
  have h := weighted_parity_bound (rules K) hp ha hd (exps K v).toList
    (fun e he => Finset.mem_toList.mpr ((mem_exps hk).mpr he))
    (Nat.lt_log2_self (n := s.length)).le
  simpa [v] using h

def words (f : A → X → Bool) := Set.range (fun x => fun a => f a x)

theorem lemma_9_2 [Fintype A] (hk : ∀ i, 1 ≤ K i)
    (hp : ∀ a, Weighted (allowed K) (allIndices I) u 1 (P a))
    (ha : ∀ a x, Parity (P a x) (if f a x then 1 else 0))
    (hh : 1 ≤ (words f).ncard) :
    Real.log (words f).ncard / Real.log 2 ≤
      2 * ∑ i, Real.log (12*K i) / Real.log 2 := by
  let S := words f
  have existsRep : ∀ y : S, ∃ x : X, (fun a => f a x) = y.val := fun y => y.property
  choose rep hr using existsRep
  let s := (allIndices S).map rep
  have hs : s.length = (words f).ncard := by
    change _ = Nat.card S
    simp [s,allIndices,Nat.card_eq_fintype_card]
  have hinj : Function.Injective (word f (allIndices A) ∘ rep) := by
    intro x y he
    apply Subtype.ext
    rw [← hr,← hr]
    change (allIndices A).map (fun a => f a (rep x)) =
      (allIndices A).map (fun a => f a (rep y)) at he
    funext a
    exact List.map_inj_left.mp he a (by simp [allIndices])
  have hd : (s.map (word f (allIndices A))).Nodup := by
    dsimp only [s]
    rw [List.map_map]
    exact (Finset.nodup_toList _).map hinj
  have ht := sample_bound hk s (allIndices A) hp (fun a x _ => ha a x) hd (hs.symm ▸ hh)
  rw [hs] at ht
  rw [← Finset.sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (Real.log_nonneg (by norm_num))

end
end TensorLimits.Weights
