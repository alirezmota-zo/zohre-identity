import Geometry.LocalSelection
import Mathlib.Data.Matrix.Block

/-! Restoring all omitted rows from a largest nonzero minor. -/
noncomputable section
namespace TensorLimits.LocalSelection
open Finset Matrix
open scoped Classical
variable {ι J : Type} [Fintype J] {r : ℕ}

def border (U : Matrix (Fin r) (Fin r) ℤ) (b v : Fin r → ℤ) (z : ℤ) :=
  fromBlocks U (of fun i (_ : Unit) => b i) (of fun (_ : Unit) i => v i)
    (of fun (_ _ : Unit) => z)

lemma extend_row (U : Matrix (Fin r) (Fin r) ℤ) (b v : Fin r → ℤ) (z u : ℤ)
    (c : Fin r → ℤ) (hU : U.det ≠ 0) (h : (border U b v z).det = 0)
    (hc : U *ᵥ c = u • b) : v ⬝ᵥ c = u * z := by
  let B : Matrix (Fin r) Unit ℤ := of fun i _ => b i
  let C : Matrix (Fin r) Unit ℤ := of fun i _ => c i
  let V : Matrix Unit (Fin r) ℤ := of fun _ i => v i
  let D : Matrix Unit Unit ℤ := of fun _ _ => z
  let E : Matrix Unit Unit ℤ := of fun _ _ => u
  have hb : U * (-C) + B * E = 0 := by
    rw [Matrix.mul_neg]
    ext i j
    simp only [add_apply,neg_apply,zero_apply,Matrix.mul_apply,B,C,E,of_apply,
      Fintype.sum_unique]
    have ht := congrFun hc i
    simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at ht
    rw [ht,mul_comm (b i),neg_add_cancel]
  have ht : ((fromBlocks U B V D) * (fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ)
      (-C) (0 : Matrix Unit (Fin r) ℤ) E)).det = 0 := by
    rw [det_mul]
    change (border U b v z).det * _ = 0
    rw [h,zero_mul]
  rw [fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,add_zero,hb,
    det_fromBlocks_zero₁₂,det_unique (n:=Unit)] at ht
  have hs := (mul_eq_zero.mp ht).resolve_left hU
  rw [Matrix.mul_neg] at hs
  simp only [add_apply,neg_apply,Matrix.mul_apply,V,C,D,E,of_apply,
    Fintype.sum_unique] at hs
  unfold dotProduct
  rw [mul_comm u z]
  exact (neg_add_eq_zero.mp hs)

def full (A : Matrix ι J ℤ) (ρ : Fin r → ι) :=
  ∀ (f : Fin r → J) (i : ι) (j : J),
    (border (mat (A.submatrix ρ id) f) (fun a => A (ρ a) j)
      (fun a => A i (f a)) (A i j)).det = 0

theorem all_rows (A : Matrix ι J ℤ) (ρ : Fin r → ι) (hr : full A ρ)
    (f₀ : Fin r → J) (h₀ : (mat (A.submatrix ρ id) f₀).det ≠ 0) :
    ∃ S : Finset J, 2^S.card ≤ 2^r * minor (A.submatrix ρ id) f₀ ∧
      ∀ p : ℕ, 2 ≤ p → ∃ f ∈ bases S r,
        (mat (A.submatrix ρ id) f).det ≠ 0 ∧ SpansAt A f p := by
  obtain ⟨S,hs,hall⟩ := simultaneous _ _ h₀
  refine ⟨S,hs,?_⟩
  intro p hp
  obtain ⟨f,hf,hu,u,hn,he⟩ := hall p hp
  refine ⟨f,hf,hu,u,hn,?_⟩
  intro j
  obtain ⟨c,hc⟩ := he j
  refine ⟨c,?_⟩
  funext i
  exact extend_row _ _ _ _ u c hu (hr f i j) hc
end TensorLimits.LocalSelection
