import Geometry.RatioBits
import Geometry.RatioEncoding
import Geometry.RatioFamily
import Geometry.RatioMinor
import Geometry.RatioPivot
import Geometry.RatioRank

/-! Lemma 7.2. Separate the vanishing patterns of the minors first.
Within one pattern all the relevant rational tests have a common domain.
For each test its denominator is independent of the word being detected.
This lets us divide a whole evaluation column by one common scalar. -/
noncomputable section
namespace TensorLimits.RatioModules
open TensorLimits.RatioMinor TensorLimits.RatioEncoding TensorLimits.LocalRatios
open scoped Classical

variable {r s a p : ℕ} {X : Type} [Fintype X]

def pattern (A : Matrix (Fin r) (Fin s) ℚ) (j : Index r s) : Prop :=
  (poly j).eval (point A) ≠ 0

def projected (p a : ℕ) (A : Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r)) :=
  InModule (p : ℤ) a (RatioPivot.proj A I)

/-- Count module lists among matrices with the same nonzero minors. -/
theorem within_pattern (hp : LocalRatios.Prime (p:ℤ))
    (A : X → Matrix (Fin r) (Fin s) ℚ) (S : Index r s → Prop)
    (hs : ∀ x, pattern (A x) = S)
    (hi : Function.Injective (fun x => projected p a (A x))) :
    Fintype.card X ≤ (Fintype.card (Index r s) * Fintype.card (Index r s) *
      ((a+1)*(2*r*p^a)*p)+1)^(r*s) := by
  let J := Index r s × {j : Index r s // S j}
  let f : J → RatioDegree.Pair (Fin r × Fin s) := fun j =>
    ⟨poly j.1,poly j.2.val⟩
  let z (x : X) := point (A x)
  let v (x : X) (j : J) := (poly j.1).eval (z x) / (poly j.2.val).eval (z x)
  have hm (x : X) (j : Index r s) :
      (A x |>.submatrix j.2.1 j.2.2).det ≠ 0 ↔ S j := by
    rw [← poly_eval, ← hs x]
    rfl
  have hd (j : J) : (f j).Bound r := ⟨poly_degree _,poly_degree _⟩
  have hv (x : X) (j : J) : (f j).At (z x) (v x j) := by
    have hn : (poly j.2.val).eval (z x) ≠ 0 := by
      change pattern (A x) j.2.val
      rw [hs]
      exact j.2.property
    exact ⟨hn,(div_mul_cancel₀ _ hn).symm⟩
  have ht (x y : X) (h : ∀ j, Integral (p:ℤ) (v x j) →
      Integral (p:ℤ) (v y j) ∧ Cong (p:ℤ) a (v x j) (v y j)) : x = y := by
    apply hi
    funext I
    apply RatioPivot.module_eq hp (A x) (A y) _ _ I
    · intro k hk u w
      let j : Index r s := ⟨⟨k,Nat.lt_succ_of_le hk⟩,u,w⟩
      exact not_iff_not.mp ((hm x j).trans (hm y j).symm)
    · intro k hk u t w hn
      let i : Index r s := ⟨⟨k,Nat.lt_succ_of_le hk⟩,u,w⟩
      let j : Index r s := ⟨⟨k,Nat.lt_succ_of_le hk⟩,t,w⟩
      have he := h (j,⟨i,(hm x i).mp hn⟩)
      simp only [v,z,poly_eval] at he
      exact he
  obtain ⟨F,hF,hsep⟩ := RatioFamily.separate hp f hd z v hv ht
  have hb := RatioRank.card_bound hp F z hF hsep
  have hj : Fintype.card J ≤ Fintype.card (Index r s) * Fintype.card (Index r s) := by
    rw [show Fintype.card J = _ from Fintype.card_prod _ _]
    exact Nat.mul_le_mul_left _ (Fintype.card_subtype_le S)
  rw [Fintype.card_prod (Fin r) (Fin s),Fintype.card_fin,Fintype.card_fin] at hb
  exact hb.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _) _)

/-- A finite family distinguishable by some row-set query is small. -/
theorem count (hp : p.Prime) (A : X → Matrix (Fin r) (Fin s) ℚ)
    (hi : Function.Injective (fun x => projected p a (A x))) :
    Fintype.card X ≤ 2^RatioBits.width r s a p := by
  refine le_trans ?_ (RatioBits.card_le (index_card r s))
  refine split_count (fun x => pattern (A x)) ?_ ?_
  · intro T _ u hu
    have hb := RatioSupport.support_bound (poly (r:=r) (s:=s)) poly_degree
      (fun x => point (A (u x))) (by
        intro x y h
        apply hu
        funext j
        exact propext (not_congr (h j)))
    simpa only [Fintype.card_prod,Fintype.card_fin] using hb
  · intro S T _ u hu hs
    exact within_pattern (a:=a) (local_prime hp) (fun t => A (u t)) S hs
      (fun _ _ he => hu (hi he))

/-- One fixed length bit string describes every row restriction of a
rational matrix. The encoder and decoder are existential. The width
does not use the heights of the input entries. -/
theorem lemma_7_2 (r s a : ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ (write : Matrix (Fin r) (Fin s) ℚ → Fin (RatioBits.width r s a p) → Bool)
      (read : (Fin (RatioBits.width r s a p) → Bool) →
        (I : Finset (Fin r)) → (↥I → ℚ) → Prop),
      ∀ A I, read (write A) I = InModule (p:ℤ) a (RatioPivot.proj A I) := by
  obtain ⟨write,read,h⟩ := encoding (projected (r:=r) (s:=s) p a)
    (RatioBits.width r s a p) (fun _ _ v hv => count (a:=a) hp v hv)
  exact ⟨write,read,fun A I => congrFun (h A) I⟩

end TensorLimits.RatioModules
