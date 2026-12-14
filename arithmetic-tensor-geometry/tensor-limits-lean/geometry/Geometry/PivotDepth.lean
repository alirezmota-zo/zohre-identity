import Geometry.MinorDepth
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Cramer's rule and projection in the minor argument of Lemma 12.3. -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset
open scoped Classical

variable {ι κ τ : Type} {a d E s r : ℕ}

def MatLocal (M : Matrix ι κ ℚ) := ∀ i j, Local (M i j)
def MatDeep (a : ℕ) (M : Matrix ι κ ℚ) := ∀ i j, Deep a (M i j)

lemma deep_zero (a : ℕ) : Deep a 0 := ⟨0,Local.zero,by simp⟩
lemma Deep.isLocal {x : ℚ} (h : Deep a x) : Local x := by
  obtain ⟨u,hu,rfl⟩ := h
  exact (Local.two.pow a).mul hu

lemma MatLocal.mul [Fintype κ] {A : Matrix ι κ ℚ} {B : Matrix κ τ ℚ}
    (ha : MatLocal A) (hb : MatLocal B) : MatLocal (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => rw [sum_empty]; exact Local.zero
  | insert k t hk ih => rw [sum_insert hk]; exact ((ha i k).mul (hb k j)).add ih

lemma MatDeep.mul_left [Fintype κ] {A : Matrix ι κ ℚ} {B : Matrix κ τ ℚ}
    (hb : MatDeep a B) (ha : MatLocal A) : MatDeep a (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => rw [sum_empty]; exact deep_zero _
  | insert k t hk ih => rw [sum_insert hk]; exact ((hb k j).scale (ha i k)).add ih

lemma MatDeep.mul_right [Fintype κ] {A : Matrix ι κ ℚ} {B : Matrix κ τ ℚ}
    (ha : MatDeep a A) (hb : MatLocal B) : MatDeep a (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => rw [sum_empty]; exact deep_zero _
  | insert k t hk ih =>
    rw [sum_insert hk,mul_comm (A i k)]
    exact ((ha i k).scale (hb k j)).add ih

lemma MatDeep.shift {A : Matrix ι κ ℚ} (ha : MatDeep a A) (e : ℕ) :
    MatDeep (e+a) ((2:ℚ)^e • A) := by
  intro i j
  obtain ⟨u,hu,he⟩ := ha i j
  exact ⟨u,hu,by rw [Matrix.smul_apply,smul_eq_mul,he,pow_add,mul_assoc]⟩

def rowPicker (p : Fin s → ι) : Matrix (Fin s) ι ℚ :=
  Matrix.of fun i j => if p i = j then 1 else 0

lemma picker_local (p : Fin s → ι) : MatLocal (rowPicker p) := by
  intro i j
  simp only [rowPicker,of_apply]
  split
  · exact Local.one
  · exact Local.zero

lemma cramer_close (N : Matrix (Fin s) ι ℚ) (p : Fin s → ι) (pinj : Function.Injective p)
    (hdet : IsUnit (N.submatrix id p).det)
    (he : ∀ i j, j ∉ Set.range p →
      Deep (d+1) (((N.submatrix id p).updateCol i (fun k => N k j)).det /
        (N.submatrix id p).det)) :
    MatDeep (d+1) ((N.submatrix id p)⁻¹ * N - rowPicker p) := by
  let A := N.submatrix id p
  intro i j
  rw [Matrix.sub_apply,rowPicker,of_apply]
  by_cases h : j ∈ Set.range p
  · obtain ⟨k,rfl⟩ := h
    have hh : ((N.submatrix id p)⁻¹ * N) i (p k) = (A⁻¹ * A) i k := rfl
    rw [hh,Matrix.nonsing_inv_mul A hdet,Matrix.one_apply,pinj.eq_iff]
    by_cases h : i = k <;> simp [h,deep_zero]
  · have hh : p i ≠ j := fun e => h ⟨i,e⟩
    rw [if_neg hh,sub_zero]
    have hh' : A.det * (A⁻¹ * N) i j = (A.updateCol i (fun k => N k j)).det := by
      have hc := congrFun (A.det_smul_inv_mulVec_eq_cramer (fun k => N k j) hdet) i
      rw [Matrix.cramer_apply] at hc
      exact hc
    have he' : (A.updateCol i (fun k => N k j)).det / A.det = (A⁻¹ * N) i j :=
      (div_eq_iff hdet.ne_zero).mpr (by rw [mul_comm]; exact hh'.symm)
    change Deep _ ((A⁻¹ * N) i j)
    rw [← he']
    exact he _ _ h

/-- N has a local preimage for 2^E times the coordinate vectors. A chosen
column basis is isolated by a gap of d+1 on all single exchanges. An
order-r block of the corresponding rows of V is surjective at depth d
after a local row projection. Then NV has a minor of depth at most
(E+d)r. -/
theorem pivot_witness [Fintype ι] [Fintype κ] (N : Matrix (Fin s) ι ℚ)
    (V : Matrix ι κ ℚ) (hV : MatLocal V) (p : Fin s → ι) (pinj : Function.Injective p)
    (hdet : IsUnit (N.submatrix id p).det)
    (he : ∀ i j, j ∉ Set.range p →
      Deep (d+1) (((N.submatrix id p).updateCol i (fun k => N k j)).det /
        (N.submatrix id p).det))
    (Z : Matrix ι (Fin s) ℚ) (hz : MatLocal Z) (hN : N*Z = (2:ℚ)^E • (1 : Matrix (Fin s) (Fin s) ℚ))
    (W : Matrix (Fin r) (Fin s) ℚ) (R : Matrix κ (Fin r) ℚ)
    (hw : MatLocal W) (hr : MatLocal R)
    (hblock : W * (rowPicker p * V) * R = (2:ℚ)^d • (1 : Matrix (Fin r) (Fin r) ℚ)) :
    ∃ f : Fin r → Fin s, ∃ g : Fin r → κ, ¬Deep ((E+d)*r+1) ((N*V).submatrix f g).det := by
  let Y := (N.submatrix id p)⁻¹
  have hc : MatDeep (d+1) (Y * N - rowPicker p) := cramer_close N p pinj hdet he
  have hY : MatLocal (Y*N) := by
    intro i j
    have h := (hc i j).isLocal.add (picker_local p i j)
    simpa using h
  have hs : MatLocal ((2:ℚ)^E • Y) := by
    have h := hY.mul hz
    rwa [Matrix.mul_assoc,hN,Matrix.mul_smul,Matrix.mul_one] at h
  have ht := (((hc.mul_right hV).mul_left hw).mul_right hr).shift E
  have ht' : MatDeep (E+d+1) (W*((2:ℚ)^E • Y)*(N*V)*R -
      (2:ℚ)^(E+d) • (1 : Matrix (Fin r) (Fin r) ℚ)) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,hblock,smul_sub,smul_smul,← pow_add,
      ← Nat.add_assoc] at ht
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using ht
  refine witness_minor _ _ R (hw.mul hs) hr ?_
  exact fun i j => ht' i j

end TensorLimits.Interpolation
