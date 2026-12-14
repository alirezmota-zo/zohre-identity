import Discovery.Breakpoint
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A full-rank minor in the small error

Restrict all but the final site to a common label. The sum of the error
and the product matrix is integral and reduces to the identity modulo two.
-/

namespace Discovery.Review
open ArithmeticBlock Alphabet Matrix

private theorem rank_sum_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℚ) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Choose independent rows, then independent columns in the resulting matrix. -/
private theorem full_minor {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) :
    ∃ f g : Fin A.rank → Fin N, (A.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨κ, u, hu, hspan, hli⟩ := exists_linearIndependent' ℚ A.row
  letI := Fintype.ofInjective u hu
  have hc : Fintype.card κ = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := u ∘ e
  let B := A.submatrix f id
  have hi : LinearIndependent ℚ B.row := hli.comp e e.injective
  have hr : B.rank = A.rank := by rw [hi.rank_matrix, Fintype.card_fin]
  obtain ⟨ι, v, hv, hspan', hli'⟩ := exists_linearIndependent' ℚ B.col
  letI := Fintype.ofInjective v hv
  have hc' : Fintype.card ι = A.rank := by
    exact (finrank_span_eq_card hli').symm.trans
      (by rw [hspan', ← B.rank_eq_finrank_span_cols, hr])
  let e' := (Fintype.equivFinOfCardEq hc').symm
  let g := v ∘ e'
  have hj : LinearIndependent ℚ (A.submatrix f g).col := hli'.comp e' e'.injective
  exact ⟨f, g, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hj))⟩

private theorem full_rank_mod_two {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ)
    (h : ∀ i j, ∃ t : ℤ, A i j = t ∧ (t : ZMod 2) = if i = j then 1 else 0) :
    A.rank = N := by
  choose f hf hm using h
  let C : Matrix (Fin N) (Fin N) ℤ := Matrix.of f
  have hC : C.map (fun i => (i : ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hm i j
  have hdet : C.det ≠ 0 := by
    have hu : (C.det : ZMod 2) = 1 := by rw [Int.cast_det, hC, Matrix.det_one]
    intro h0
    rw [h0, Int.cast_zero] at hu
    exact zero_ne_one hu
  have hQ : A = C.map (fun i => (i : ℚ)) := by
    ext i j
    exact hf i j
  have hunit : IsUnit A.det := by
    rw [hQ, ← Int.cast_det, isUnit_iff_ne_zero]
    exact_mod_cast hdet
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hunit), Fintype.card_fin]

/-- The resulting square error minor has size at least the rank shortfall.
The product matrix restricted to the same rows and columns still has rank at most M. -/
theorem slice {n d M b q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (HW : Wireless n d M b q) (hm : M < 2^n) :
    ∃ (r : ℕ) (_ : 2^n ≤ M+r) (_ : r ≤ 2^n) (E Z : Matrix (Fin r) (Fin r) ℚ),
      E.det ≠ 0 ∧ (∀ i j, |E i j| ≤ ((2:ℚ)^(q+(d+1)*n))⁻¹) ∧
      (∀ i j, OnGrid b (Z i j)) ∧ (∀ i j, OnGrid 0 (E i j + Z i j)) ∧ Z.rank ≤ M := by
  obtain ⟨u,v,G,E,hpoint,_⟩ := HW
  let A : Matrix (Fin (2^n)) (Fin M) ℚ := Matrix.of fun i t => ∏ _ : Fin d, u t i
  let B : Matrix (Fin M) (Fin (2^n)) ℚ := Matrix.of v
  let F : Matrix (Fin (2^n)) (Fin (2^n)) ℚ := Matrix.of fun i j => E (fun _ => i) j
  have hw (i j : Fin (2^n)) :
      ∃ t : ℤ, (A*B + F) i j = t ∧ (t : ZMod 2) = if i = j then 1 else 0 := by
    obtain ⟨he,_,⟨w,hw⟩,_⟩ := hpoint (fun _ => i) j
    have htest : (∀ _ : Fin d, i = j) ↔ i = j :=
      ⟨fun H => H ⟨0, hd⟩, fun h => fun _ => h⟩
    have he' : ((if i=j then 1 else 0 : ℤ) : ℚ) =
        (A*B) i j + (2:ℚ)^q * w + F i j := by
      simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero, Matrix.mul_apply,
        Matrix.of_apply, A, B, F, htest, hw] using he
    refine ⟨(if i=j then 1 else 0) - 2^q*w, ?_, ?_⟩
    · rw [Matrix.add_apply, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, he']
      ring
    · have htwo : (2:ZMod 2) = 0 := by decide
      push_cast
      rw [htwo, zero_pow (by omega : q ≠ 0), zero_mul, sub_zero]
  have hN : 0 < F.rank ∧ 2^n ≤ M + F.rank := by
    have hsum := rank_sum_le (A*B) F
    rw [full_rank_mod_two _ hw] at hsum
    have hZ := (Matrix.rank_mul_le_left A B).trans A.rank_le_width
    omega
  obtain ⟨f,g,hfg⟩ := full_minor F
  refine ⟨F.rank,hN.2,F.rank_le_width,F.submatrix f g,(A*B).submatrix f g,hfg,?_,?_,?_,?_⟩
  · intro i j
    exact (hpoint (fun _ => f i) (g j)).2.2.2
  · intro i j
    exact (hpoint (fun _ => f i) (g j)).2.1
  · intro i j
    obtain ⟨t,ht,_⟩ := hw (f i) (g j)
    refine ⟨t,?_⟩
    rw [pow_zero, one_mul, add_comm]
    exact ht
  · rw [Matrix.submatrix_mul A B f id g Function.bijective_id]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

end Discovery.Review
