import Geometry.MaskPacking
import Geometry.MaskLengths

/-! The modular column estimate in the proof of Theorem 7.1.
All masks use one matrix family. No height bound on the rational parameters
is imposed. Distinct columns may use different masks. -/
noncomputable section
namespace TensorLimits.MaskColumns
open MaskLengths Function
open scoped Classical

variable {r s w b d : ℕ} {X J : Type} [Fintype J] [Fintype X]

def allowed (w b d : ℕ) (A : ℕ → Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r))
    (u : ↥I → ℤ) : Prop :=
  (∀ i, u i = 0 ∨ u i = 1) ∧
    ∃ v g e : ↥I → ℤ, (∀ i, (2:ℤ)^d * |e i| ≤ (2:ℤ)^b) ∧
      (∀ i, v i = (2:ℤ)^b * (u i + w * g i) + e i) ∧
      MaskCRT.member (modulus w b d) A I v

theorem single (hw : 2 ≤ w) (hd : 8 ≤ d)
    (A : ℕ → Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r))
    (u : X → ↥I → ℤ) (hi : Injective u)
    (ha : ∀ x, allowed w b d A I (u x)) :
    Fintype.card X ^ max w.log2 d ≤ 2^(12*(b+max w.log2 d)*s) := by
  choose v g e he hv hm using fun x => (ha x).2
  have hb := fun x => (ha x).1
  have hQ : 0 < (2:ℕ)^b := Nat.pow_pos (by decide)
  have hr : ∀ x i, v x i = (↑((2:ℕ)^b) : ℤ)*(u x i + w*g x i) + e x i := by
    simpa using hv
  by_cases h : d ≤ w.log2
  · rw [max_eq_left h]
    rw [modulus,if_pos h] at hm
    obtain ⟨hc,hq,ht⟩ := ternary hw (hd.trans h)
    have hh : (256:ℤ) ≤ 2^d := by
      exact_mod_cast (show (256:ℕ) ≤ 2^d from Nat.pow_le_pow_right (by decide : 0 < 2) hd)
    exact packed (by omega) hq ht (MaskPacking.ternary_count hQ hc A I u v g e hb hi
      (fun x i => by
        simpa using (mul_le_mul_of_nonneg_right hh (abs_nonneg (e x i))).trans (he x i)) hr hm)
  · rw [max_eq_right (by omega : w.log2 ≤ d)]
    rw [modulus,if_neg h] at hm
    obtain ⟨hc,hl,hq,ht⟩ := binary hw hd (by omega : w.log2 < d)
    have hh : (4:ℤ) * ((w^(blocks w d-1)*2^digits w d:ℕ) : ℤ) ≤ 2^d := by
      exact_mod_cast hl
    exact packed (by omega) hq ht (MaskPacking.binary_count hQ hc hw A I u v g e hb hi
      (fun x i => by
        simpa using (mul_le_mul_of_nonneg_right hh (abs_nonneg (e x i))).trans (he x i)) hr hm)

theorem array (hw : 2 ≤ w) (hd : 8 ≤ d)
    (A : ℕ → Matrix (Fin r) (Fin s) ℚ) (I : J → Finset (Fin r))
    (u : X → (j : J) → ↥(I j) → ℤ) (hi : Injective u)
    (ha : ∀ x j, allowed w b d A (I j) (u x j)) :
    Fintype.card X ^ max w.log2 d ≤
      2^(12*(b+max w.log2 d)*s*Fintype.card J) := by
  let R (j : J) := Set.range (fun x => u x j)
  have hj (j : J) : Fintype.card (↥(R j)) ^ max w.log2 d ≤ 2^(12*(b+max w.log2 d)*s) := by
    apply single hw hd A (I j) Subtype.val Subtype.val_injective
    rintro ⟨z,x,rfl⟩
    exact ha x j
  let f (x : X) (j : J) : ↥(R j) := ⟨u x j,x,rfl⟩
  have hin : Injective f := by
    intro x y hh
    exact hi (funext fun j => congrArg Subtype.val (congrFun hh j))
  calc
    _ ≤ Fintype.card ((j : J) → ↥(R j)) ^ max w.log2 d :=
      Nat.pow_le_pow_left (Fintype.card_le_of_injective f hin) _
    _ = ∏ j, Fintype.card (↥(R j)) ^ max w.log2 d := by
      rw [Fintype.card_pi,Finset.prod_pow]
    _ ≤ ∏ _j : J, 2^(12*(b+max w.log2 d)*s) :=
      Finset.prod_le_prod' (fun j _ => hj j)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Nat.pow_mul 2 (12*_ *s)]

end TensorLimits.MaskColumns
