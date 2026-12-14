import Geometry.MaskPacking
import Geometry.MaskGrowth
import Geometry.MaskDenominator

/-! Packing rational vectors near distinct binary words.
After clearing a common denominator, one may choose the modulus freely.
A ternary code of arbitrary length removes the denominator from the count. -/
noncomputable section
namespace TensorLimits.MaskRational
open TensorLimits.LocalRatios
open scoped Classical
variable {r s : ℕ} {X : Type} [Fintype X]

theorem exact_member (m : ℕ) (A : Matrix (Fin r) (Fin s) ℚ)
    (I : Finset (Fin r)) (v : ↥I → ℤ)
    (hv : RatioPivot.proj A I (fun i => (v i : ℚ))) :
    MaskCRT.member m (fun _ => A) I v := by
  intro p hp
  have h := RatioEncoding.local_prime (Nat.prime_of_mem_primeFactors hp)
  exact ⟨_,hv,fun i => Integral.int h (v i),fun _ => Cong.refl h _ _⟩

theorem scaled (A : Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r))
    (u : ↥I → ℚ) (hu : RatioPivot.proj A I u)
    (Q : ℕ) (v : ↥I → ℤ) (hv : ∀ i, (v i : ℚ) = Q * u i) :
    RatioPivot.proj A I (fun i => (v i : ℚ)) := by
  obtain ⟨c,hc⟩ := hu
  refine ⟨fun j => (Q:ℚ) * c j,fun i => ?_⟩
  simp only [hv i,hc i,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)

/-- A rational column space with s generators can approximate at most
3^s distinct binary words on one fixed set of rows, at tolerance 1/8. -/
theorem packing (A : Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r))
    (b : X → ↥I → ℤ) (hb : ∀ x i, b x i = 0 ∨ b x i = 1)
    (hi : Function.Injective b)
    (h : ∀ x, ∃ u, RatioPivot.proj A I u ∧ ∀ i, |u i - (b x i:ℚ)| ≤ 1/8) :
    Fintype.card X ≤ 3^s := by
  choose u hu he using h
  obtain ⟨Q,v,e,hQ,hv,hr,he'⟩ := MaskDenominator.clear b u he
  apply MaskGrowth.strip (Q:=Q)
  intro j
  let m := Q*3^j
  let g : X → ↥I → ℤ := fun _ _ => 0
  have hrep (x : X) (i : ↥I) :
      v x i = (Q:ℤ)*(b x i + ((3^j:ℕ):ℤ)*g x i) + e x i := by
    simpa [g] using hr x i
  have hm (x : X) : MaskCRT.member m (fun _ => A) I (v x) :=
    exact_member m A I (v x) (scaled A I (u x) (hu x) Q (v x) (hv x))
  let f (x : Fin j → X) (i : ↥I) := ∑ k : Fin j, (3:ℤ)^k.val * v (x k) i
  have hf (x : Fin j → X) : MaskCRT.member m (fun _ => A) I (f x) :=
    MaskPacking.closed_sum (fun _ => A) I (fun k => v (x k))
      (fun k => hm (x k)) (fun k => (3:ℤ)^k.val)
  have hp : 0 < m := Nat.mul_pos hQ (Nat.pow_pos (by decide))
  simpa only [Fintype.card_fun,Fintype.card_fin] using MaskCRT.count hp
    (fun _ => A) I f hf (MaskTernary.inject_eighth hQ le_rfl b v g e hb hi he' hrep)

end TensorLimits.MaskRational
