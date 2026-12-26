import Discovery.Main
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Jacobson.Ring

/-! Specialization of finite separated decompositions without a descent assumption.
Only the coefficients that occur on the finite table are adjoined. -/
noncomputable section
namespace Discovery.Interpolation
open Transfer
open scoped Classical
variable {V A : Type} [Fintype V] [Fintype A]

/-- A separating decomposition of a rational table over ℂ specializes over
a finite simple extension of ℚ, preserving the index, sides and every entry. -/
theorem specialize_finite (Z : (V → A) → ℚ) : Specialize Z := by
  classical
  intro I hf T
  let S := Set.range (fun p : I × (V → A) => T.l p.1 p.2) ∪
    Set.range (fun p : I × (V → A) => T.r p.1 p.2)
  have fs : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let B := Algebra.adjoin ℚ S
  letI : Algebra.FiniteType ℚ B := Algebra.FiniteType.adjoin_of_finite fs
  let l : I → (V → A) → B := fun i x =>
    ⟨T.l i x, Algebra.subset_adjoin (Set.mem_union_left _ ⟨(i,x), rfl⟩)⟩
  let r : I → (V → A) → B := fun i x =>
    ⟨T.r i x, Algebra.subset_adjoin (Set.mem_union_right _ ⟨(i,x), rfl⟩)⟩
  have he : ∀ x, algebraMap ℚ B (Z x) = ∑ i, l i x * r i x := by
    intro x
    apply (show Function.Injective B.val from fun _ _ h => Subtype.ext h)
    rw [B.val.commutes, map_sum]
    simp only [map_mul]
    exact T.eqn x
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  letI := Ideal.Quotient.field m
  let K := B ⧸ m
  letI : Module.Finite ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ (B ⧸ m)
  let φ : B →ₐ[ℚ] K := Ideal.Quotient.mkₐ ℚ m
  refine ⟨K, inferInstance, inferInstance, ⟨Field.powerBasisOfFiniteOfSeparable ℚ K⟩,
      ⟨⟨T.s, fun i x => φ (l i x), fun i x => φ (r i x), T.proper, ?_, ?_, ?_⟩⟩⟩
  · intro i x y h
    exact congrArg φ (Subtype.ext (T.lhs i x y h))
  · intro i x y h
    exact congrArg φ (Subtype.ext (T.rhs i x y h))
  · intro x
    simpa only [map_sum, map_mul, AlgHom.commutes] using congrArg φ (he x)

theorem finite_field_input [Nonempty V] (Z : (V → A) → ℚ) : FieldInput Z :=
  field_input (specialize_finite Z)

end Discovery.Interpolation
end

#print axioms Discovery.Interpolation.specialize_finite
#print axioms Discovery.Interpolation.finite_field_input
