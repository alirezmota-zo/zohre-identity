import Geometry.Interpolation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Local depth transfer to minors. A product with local matrices preserves
divisibility of all minors of a given order. Hence an identity block up to
a power of two and an odd perturbation witnesses a shallow minor. -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset
open scoped Classical

variable {ι κ : Type} {a b r : ℕ}

private theorem local_prod (s : Finset ι) (f : ι → ℚ) (h : ∀ i, Local (f i)) :
    Local (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Local.one
  | insert i s hi ih => rw [prod_insert hi]; exact (h i).mul ih

private theorem deep_sum (s : Finset ι) (f : ι → ℚ) (h : ∀ i, Deep a (f i)) :
    Deep a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Local.zero,by simp⟩
  | insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

private theorem agree_sum (s : Finset ι) (f g : ι → ℚ) (h : ∀ i, Agree (f i) (g i)) :
    Agree (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact Agree.refl _
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add ih

private theorem agree_prod (s : Finset ι) (f g : ι → ℚ)
    (h : ∀ i, Agree (f i) (g i)) (hg : ∀ i, Local (g i)) :
    Agree (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact Agree.refl _
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    refine (ih.scale ((h i).local_of (hg i))).trans ?_
    rw [mul_comm (f i),mul_comm (g i)]
    exact (h i).scale (local_prod _ _ hg)

theorem odd_det (U : Matrix (Fin r) (Fin r) ℚ)
    (h : ∀ i j, Agree (U i j) ((1 : Matrix (Fin r) (Fin r) ℚ) i j)) :
    Agree U.det 1 := by
  have hg (i j : Fin r) : Local ((1 : Matrix (Fin r) (Fin r) ℚ) i j) := by
    rw [Matrix.one_apply]; split
    · exact Local.one
    · exact Local.zero
  have he : Agree U.det (1 : Matrix (Fin r) (Fin r) ℚ).det := by
    rw [det_apply',det_apply']
    apply agree_sum
    intro σ
    exact (agree_prod _ _ _ (fun i => h (σ i) i) (fun i => hg (σ i) i)).scale
      (Local.int _)
  rwa [det_one] at he

theorem shallow_scaled (a : ℕ) (U : Matrix (Fin r) (Fin r) ℚ)
    (h : ∀ i j, Agree (U i j) ((1 : Matrix (Fin r) (Fin r) ℚ) i j)) :
    ¬Deep (a*r+1) (((2:ℚ)^a) • U).det := by
  rw [det_smul,Fintype.card_fin,← pow_mul]
  obtain ⟨u,hu,he⟩ := odd_det U h
  rintro ⟨v,hv,hv'⟩
  rw [pow_succ,mul_assoc] at hv'
  have hd := mul_left_cancel₀ (by positivity : (2:ℚ)^(a*r) ≠ 0) hv'
  exact unit_odd _ hu _ hv (he.symm.trans hd)

section Transfer
variable [Fintype ι] [Fintype κ]

theorem expand_det (M : Matrix (Fin r) ι ℚ) (L : Matrix ι (Fin r) ℚ) :
    (M*L).det = ∑ f : Fin r → ι, (∏ i, L (f i) i) *
      (M.submatrix id f).det := by
  rw [det_apply']
  simp only [Matrix.mul_apply,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun f _ => ?_)
  rw [det_apply',mul_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  simp only [Finset.prod_mul_distrib,submatrix_apply,id_eq]
  ring

theorem deep_right (M : Matrix (Fin r) ι ℚ) (L : Matrix ι (Fin r) ℚ)
    (hl : ∀ i j, Local (L i j)) (h : ∀ f : Fin r → ι, Deep a (M.submatrix id f).det) :
    Deep a (M*L).det := by
  rw [expand_det]
  exact deep_sum _ _ fun f => (h f).scale (local_prod _ _ fun i => hl _ _)

theorem deep_left (M : Matrix ι (Fin r) ℚ) (L : Matrix (Fin r) ι ℚ)
    (hl : ∀ i j, Local (L i j)) (h : ∀ f : Fin r → ι, Deep a (M.submatrix f id).det) :
    Deep a (L*M).det := by
  rw [← det_transpose,transpose_mul]
  apply deep_right _ _ (fun i j => hl j i)
  intro f
  rw [← det_transpose]
  exact h f

theorem transfer_minor (M : Matrix ι κ ℚ) (L : Matrix (Fin r) ι ℚ)
    (R : Matrix κ (Fin r) ℚ) (hl : ∀ i j, Local (L i j)) (hr : ∀ i j, Local (R i j))
    (h : ¬ Deep a (L*M*R).det) :
    ∃ (f : Fin r → ι) (g : Fin r → κ), ¬ Deep a (M.submatrix f g).det := by
  by_contra! hn
  apply h
  rw [Matrix.mul_assoc]
  apply deep_left _ _ hl
  intro f
  have he : (M*R).submatrix f id = M.submatrix f id * R := by
    ext i j
    simp [Matrix.mul_apply]
  rw [he]
  exact deep_right _ _ hr (hn f)

theorem witness_minor (M : Matrix ι κ ℚ) (L : Matrix (Fin r) ι ℚ)
    (R : Matrix κ (Fin r) ℚ) (hl : ∀ i j, Local (L i j)) (hr : ∀ i j, Local (R i j))
    (h : ∀ i j, Deep (a+1) ((L*M*R) i j - 2^a * (1 : Matrix (Fin r) (Fin r) ℚ) i j)) :
    ∃ (f : Fin r → ι) (g : Fin r → κ), ¬ Deep (a*r+1) (M.submatrix f g).det := by
  let U := ((2:ℚ)^a)⁻¹ • (L*M*R)
  have hp : (2:ℚ)^a ≠ 0 := by positivity
  have he : L*M*R = (2:ℚ)^a • U := by unfold U; rw [smul_inv_smul₀ hp]
  apply transfer_minor _ L R hl hr
  rw [he]
  apply shallow_scaled
  intro i j
  obtain ⟨z,hz,hz'⟩ := h i j
  rw [he,Matrix.smul_apply,smul_eq_mul,pow_succ] at hz'
  refine ⟨z,hz,?_⟩
  apply mul_left_cancel₀ hp
  linarith
end Transfer

end TensorLimits.Interpolation
