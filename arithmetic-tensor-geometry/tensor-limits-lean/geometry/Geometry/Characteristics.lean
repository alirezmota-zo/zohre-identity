import Geometry.Entropy
import Geometry.Compression
import TensorLimits.Mixed

/-! Lemma 6.2. Each word may have a different modulus,
and even a nonprime modulus is allowed. A formal identity means that all
coefficients of the substituted polynomial vanish. -/
namespace TensorLimits.Mixed
open TensorLimits.Weights TensorLimits.Signatures TensorLimits.Entropy
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype A] [Fintype I]
variable {d L : ℕ} {P : A → Raw I}

def locus (P : A → Raw I) : Set (A → Bool) :=
  {x | ∃ p : ℤ, 1 < p ∧ ∀ t : Test A,
    (∀ e, coeff (t.expand P) e = 0) → p ∣ t.eval (fun a => if x a then 1 else 0)}

theorem locus_count (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hp : ∀ a, Poly (allIndices I) d L (P a)) :
    (locus P).ncard ≤ (cost (Fintype.card A) L * (1+8*d)^Fintype.card I)^2 := by
  let s := allIndices (locus P)
  let f : A → locus P → Bool := fun a x => x.val a
  have hi : ∀ i : I, i ∈ allIndices I := by simp [allIndices]
  have hf : Function.Injective (word f (allIndices A)) := by
    intro x y h
    apply Subtype.ext
    funext a
    exact List.map_inj_left.mp h a (by simp [allIndices])
  have hu : (s.map (word f (allIndices A))).Nodup :=
    (Finset.nodup_toList _).map hf
  have ha : Admissible P f s := fun x _ => x.property
  have hs : s.length = (locus P).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simp [s,allIndices]
  have h := mixed_bound hi hL hp ha hu (Nat.lt_log2_self (n:=s.length))
  rw [hs,show (allIndices A).length = Fintype.card A by simp [allIndices],
    show (allIndices I).length = Fintype.card I by simp [allIndices]] at h
  apply word_count _ hd h
  have hb := Set.ncard_le_ncard (Set.subset_univ (locus P))
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hb

theorem lemma_6_2 (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hp : ∀ a, Poly (allIndices I) d L (P a)) (hn : 0 < (locus P).ncard) :
    lg (locus P).ncard ≤ 6 * (Fintype.card I * lg (2+d) + lg (2+Fintype.card A) +
      lg (2+lg L)) :=
  log_words hn hL (locus_count hd hL hp)

end
end TensorLimits.Mixed
