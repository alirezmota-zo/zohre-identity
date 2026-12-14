import Geometry.Entropy
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Hadamard's inequality via determinant-preserving row operations.
We project one row at a time, allowing a zero pivot and singular matrices.
Applied to a transpose this yields the required column bound. -/
namespace TensorLimits.LocalSelection
open Matrix Finset
noncomputable section

variable {r : ℕ}

private lemma energy_nonneg (v : Fin r → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

private lemma project_row (u v : Fin r → ℝ) :
    ∃ c : ℝ, (u + c • v) ⬝ᵥ v = 0 ∧
      (u + c • v) ⬝ᵥ (u + c • v) ≤ u ⬝ᵥ u := by
  by_cases hz : v ⬝ᵥ v = 0
  · have hv : v = 0 := by
      funext i
      have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_self_nonneg (v k))).mp hz i (mem_univ i)
      exact mul_self_eq_zero.mp he
    exact ⟨0,by simp [hv],by simp⟩
  let c := -(u ⬝ᵥ v) / (v ⬝ᵥ v)
  have h : u ⬝ᵥ v + c * (v ⬝ᵥ v) = 0 := by
    rw [show c * (v ⬝ᵥ v) = -(u ⬝ᵥ v) from div_mul_cancel₀ _ hz, add_neg_cancel]
  have ho : (u + c • v) ⬝ᵥ v = 0 := by rw [add_dotProduct,smul_dotProduct]; exact h
  refine ⟨c,ho,?_⟩
  rw [dotProduct_add,dotProduct_smul,ho,smul_zero,add_zero,add_dotProduct,
    smul_dotProduct,smul_eq_mul,dotProduct_comm v u]
  have hneg : u ⬝ᵥ v = -(c * (v ⬝ᵥ v)) := eq_neg_of_add_eq_zero_left h
  rw [hneg]
  nlinarith [mul_nonneg (sq_nonneg c) (energy_nonneg v)]

private def rowOrth (A : Matrix (Fin r) (Fin r) ℝ) (S : Finset (Fin r)) : Prop :=
  ∀ i ∈ S, ∀ k ∈ S, i ≠ k → A i ⬝ᵥ A k = 0

private lemma reduce_row (A : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) (S : Finset (Fin r))
    (ho : rowOrth A S) (hj : j ∉ S) :
    ∃ M : Matrix (Fin r) (Fin r) ℝ, M.det = A.det ∧ (∀ k, k ≠ j → M k = A k) ∧
      M j ⬝ᵥ M j ≤ A j ⬝ᵥ A j ∧ ∀ k ∈ S, M j ⬝ᵥ A k = 0 := by
  induction S using Finset.induction with
  | empty => exact ⟨A,rfl,fun _ _ => rfl,le_rfl,by simp⟩
  | @insert i S hi ih =>
    have hji : j ≠ i := fun he => hj (mem_insert.mpr (.inl he))
    have hj' : j ∉ S := fun h => hj (mem_insert_of_mem h)
    have ho' : rowOrth A S :=
      fun k hk l hl => ho k (mem_insert_of_mem hk) l (mem_insert_of_mem hl)
    obtain ⟨M,hd,hfix,hle,hort⟩ := ih ho' hj'
    obtain ⟨c,hc,hc'⟩ := project_row (M j) (M i)
    refine ⟨M.updateRow j (M j + c • M i), (M.det_updateRow_add_smul_self hji c).trans hd,
      fun k hk => (updateRow_ne hk).trans (hfix k hk),?_,?_⟩
    · rw [updateRow_self]
      exact hc'.trans hle
    intro k hk
    rw [updateRow_self]
    rcases mem_insert.mp hk with rfl | hk
    · rwa [← hfix _ hji.symm]
    have hne : i ≠ k := fun e => hi (e.symm ▸ hk)
    rw [add_dotProduct,smul_dotProduct,hfix i hji.symm,hort k hk,
      ho i (mem_insert_self i S) k (mem_insert_of_mem hk) hne,smul_zero,add_zero]


private lemma orthogonal_rows (A : Matrix (Fin r) (Fin r) ℝ) (S : Finset (Fin r)) :
    ∃ M : Matrix (Fin r) (Fin r) ℝ, M.det = A.det ∧ rowOrth M S ∧
      ∀ i, M i ⬝ᵥ M i ≤ A i ⬝ᵥ A i := by
  induction S using Finset.induction with
  | empty => exact ⟨A,rfl,by simp [rowOrth],fun _ => le_rfl⟩
  | @insert j S hj ih =>
    obtain ⟨M,hd,ho,hle⟩ := ih
    obtain ⟨N,he,hfix,hjle,horth⟩ := reduce_row M j S ho hj
    have hf : ∀ k ∈ S, N k = M k := by
      intro k hk
      exact hfix k (fun h => hj (h ▸ hk))
    refine ⟨N,he.trans hd,?_,?_⟩
    · intro i hi k hk hne
      rcases mem_insert.mp hi with hi' | hi' <;> rcases mem_insert.mp hk with hk' | hk'
      · exact (hne (hi'.trans hk'.symm)).elim
      · rw [hi',hf k hk',horth k hk']
      · rw [hk',dotProduct_comm,hf i hi',horth i hi']
      · rw [hf i hi',hf k hk',ho i hi' k hk' hne]
    · intro i
      by_cases heq : i = j
      · subst i
        exact hjle.trans (hle j)
      · rw [hfix i heq]
        exact hle i

theorem hadamard_rows (A : Matrix (Fin r) (Fin r) ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ j, A j ⬝ᵥ A j ≤ B^2) : |A.det| ≤ B^r := by
  obtain ⟨M,hd,ho,hle⟩ := orthogonal_rows A univ
  have hg : M * Mᵀ = diagonal (fun i => M i ⬝ᵥ M i) := by
    ext i j
    by_cases he : i = j
    · subst j
      rw [diagonal_apply_eq]
      rfl
    · rw [diagonal_apply_ne _ he]
      exact ho i (mem_univ i) j (mem_univ j) he
  apply le_of_sq_le_sq _ (pow_nonneg hb _)
  calc
    |A.det|^2 = (M * Mᵀ).det := by rw [det_mul,det_transpose,hd,sq_abs,sq]
    _ = ∏ j, M j ⬝ᵥ M j := by rw [hg,det_diagonal]
    _ ≤ ∏ _j : Fin r, B^2 :=
      prod_le_prod (fun i _ => energy_nonneg (M i)) (fun i _ => (hle i).trans (h i))
    _ = (B^r)^2 := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul,mul_comm]

/-- The Hadamard bound in the column convention, including order zero. -/
theorem hadamard {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ j, ∑ i, (A i j : ℝ)^2 ≤ B^2) : (A.det.natAbs : ℝ) ≤ B^r := by
  let M : Matrix (Fin r) (Fin r) ℝ := A.map (Int.castRingHom ℝ)
  have hh : ∀ j, Mᵀ j ⬝ᵥ Mᵀ j ≤ B^2 := by
    intro j
    simpa only [M,dotProduct,transpose_apply,map_apply,Int.coe_castRingHom,sq] using h j
  have he : (A.det : ℝ) = M.det := (Int.castRingHom ℝ).map_det A
  rw [Nat.cast_natAbs,Int.cast_abs,he,← det_transpose]
  exact hadamard_rows Mᵀ hb hh

end
end TensorLimits.LocalSelection
