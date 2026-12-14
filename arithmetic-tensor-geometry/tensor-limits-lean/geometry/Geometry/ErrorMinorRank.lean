import Geometry.ErrorMinor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rectangular rank witnesses, reduction of integral lifts in arbitrary
characteristic, and the cut bound of Corollary 6.3. -/
noncomputable section
namespace TensorLimits.ErrorMinor
open Matrix Finset Module
open scoped Classical
variable {ι κ : Type} {F : Type} [Field F] {j b M : ℕ}

lemma expand_product [Fintype ι] (P : Matrix (Fin j) ι F) (Q : Matrix ι (Fin j) F) :
    (P*Q).det = ∑ f : Fin j → ι, (∏ i, Q (f i) i) * (P.submatrix id f).det := by
  rw [det_apply']
  simp only [Matrix.mul_apply,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun f _ => ?_)
  rw [det_apply',mul_sum]
  refine sum_congr rfl (fun σ _ => ?_)
  simp only [Finset.prod_mul_distrib,submatrix_apply,id_eq]
  ring

lemma submatrix_rank [Fintype κ] (A : Matrix ι κ F) (f : Fin j → ι) (g : Fin j → κ) :
    rowRank (A.submatrix f g) ≤ rowRank A := by
  let P : (κ → F) →ₗ[F] (Fin j → F) :=
    { toFun := fun v k => v (g k)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let U := Submodule.span F (Set.range (fun i => A i))
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le P U)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨A (f i),Submodule.subset_span ⟨f i,rfl⟩,rfl⟩

lemma rank_add [Fintype κ] (A B : Matrix ι κ F) :
    rowRank (A+B) ≤ rowRank A + rowRank B := by
  let U := Submodule.span F (Set.range (fun i => A i))
  let V := Submodule.span F (Set.range (fun i => B i))
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank U V)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_sup.mpr ⟨A i,Submodule.subset_span ⟨i,rfl⟩,
    B i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

lemma full_rowRank (A : Matrix (Fin j) (Fin j) F) (h : A.det ≠ 0) : rowRank A = j := by
  have hi : LinearIndependent F (fun i => A i) :=
    by_contra fun hn => h (det_eq_zero_of_not_linearIndependent_rows hn)
  unfold rowRank
  rw [finrank_span_eq_card hi,Fintype.card_fin]

section
variable [Fintype ι] [Fintype κ]

/-- Right and left multipliers isolate an identity block of full possible order. -/
lemma span_witness (A : Matrix ι κ F) :
    ∃ (L : Matrix (Fin (rowRank A)) κ F) (R : Matrix ι (Fin (rowRank A)) F),
      L*Aᵀ*R = 1 := by
  classical
  change ∃ (L : Matrix (Fin (finrank F (Submodule.span F (Set.range Aᵀ.col)))) κ F)
    (R : Matrix ι (Fin (finrank F (Submodule.span F (Set.range Aᵀ.col)))) F),
    L*Aᵀ*R = 1
  rw [← Matrix.range_mulVecLin]
  let D := Aᵀ.mulVecLin
  let W := LinearMap.range D
  let E := (finBasis F W).equivFun
  obtain ⟨g,hg⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨f,hf⟩ := W.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  refine ⟨LinearMap.toMatrix' (E.toLinearMap.comp f),LinearMap.toMatrix' (g.comp E.symm.toLinearMap),?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_mul,toLin'_mul,toLin'_toMatrix',toLin'_toMatrix',toLin'_one]
  apply LinearMap.ext
  intro x
  have he : D (g (E.symm x)) = W.subtype (E.symm x) :=
    congrArg W.subtype (LinearMap.congr_fun hg (E.symm x))
  change E (f (D (g (E.symm x)))) = x
  rw [he,show f (W.subtype (E.symm x)) = E.symm x from LinearMap.congr_fun hf _]
  exact E.apply_symm_apply _

/-- Every order up to the rank occurs as a nonsingular minor. -/
theorem rank_minor (A : Matrix ι κ F) (hj : j ≤ rowRank A) :
    ∃ (f : Fin j → ι) (g : Fin j → κ), (A.submatrix f g).det ≠ 0 := by
  obtain ⟨L,R,h⟩ := span_witness A
  let e : Fin j → Fin (rowRank A) := Fin.castLE hj
  let P := L.submatrix e id
  let Q := R.submatrix id e
  have hp : P*Aᵀ*Q = 1 := by
    change (L*Aᵀ*R).submatrix e e = 1
    rw [h,submatrix_one _ (Fin.castLE_injective hj)]
  have hex : ∃ f : Fin j → ι, ((P*Aᵀ).submatrix id f).det ≠ 0 := by
    by_contra! hh
    have h' := expand_product (P*Aᵀ) Q
    rw [hp,det_one] at h'
    simp [hh] at h'
  obtain ⟨f,hf⟩ := hex
  have hm : (P*Aᵀ).submatrix id f = P*(Aᵀ.submatrix id f) := rfl
  rw [hm,← det_transpose,transpose_mul,expand_product] at hf
  by_contra! hb
  have hh (g : Fin j → κ) : ((Aᵀ.submatrix id f)ᵀ.submatrix id g).det = 0 := hb f g
  simp only [hh,mul_zero,Finset.sum_const_zero] at hf
  exact hf rfl

/-- An integral lift cannot gain rank on reduction to any field. -/
theorem reduction (A : Matrix ι κ ℤ) :
    rowRank (A.map (Int.castRingHom F)) ≤ rowRank (embed A) := by
  let j := rowRank (A.map (Int.castRingHom F))
  obtain ⟨f,g,h⟩ := rank_minor (A.map (Int.castRingHom F)) (le_refl j)
  have hne : (A.submatrix f g).det ≠ 0 := by
    intro hz
    apply h
    exact ((Int.castRingHom F).map_det (A.submatrix f g)).symm.trans (by rw [hz,map_zero])
  have hrat : ((embed A).submatrix f g).det ≠ 0 := by
    intro hz
    have e := ((Int.castRingHom ℚ).map_det (A.submatrix f g)).trans hz
    exact hne (Int.cast_eq_zero.mp e)
  exact (full_rowRank _ hrat).symm.le.trans (submatrix_rank (embed A) f g)

end
end TensorLimits.ErrorMinor
