import Discovery.Breakpoint
import Mathlib.LinearAlgebra.Matrix.Rank

namespace Discovery.Review
open Discovery.ArithmeticBlock Finset

private theorem grid_enlarge {b c : ℕ} {x : ℚ} (hx : OnGrid b x) (h : b ≤ c) :
    OnGrid c x := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨2^(c-b)*z, ?_⟩
  push_cast
  rw [← hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

private theorem grid_sum {ι : Type} [Fintype ι] {f : ι → ℚ} {b : ℕ}
    (h : ∀ i, OnGrid b (f i)) : OnGrid b (∑ i, f i) := by
  choose z hz using h
  exact ⟨∑ i, z i, by rw [mul_sum, Int.cast_sum]; exact sum_congr rfl (fun i _ => hz i)⟩

private theorem mixed_grid {r b : ℕ} (A Y : Matrix (Fin r) (Fin r) ℚ)
    (ha : ∀ i j, OnGrid b (A i j)) (hy : ∀ i j, OnGrid 0 (Y i j))
    (s : Finset (Fin r)) : OnGrid (b*s.card) (Matrix.of (s.piecewise A.row Y.row)).det := by
  let B := s.piecewise A.row Y.row
  let c : Fin r → ℚ := fun i => if i ∈ s then 2^b else 1
  have hentry (i j : Fin r) : ∃ z : ℤ, c i * B i j = (z : ℚ) := by
    by_cases hi : i ∈ s
    · simpa only [c, B, if_pos hi, piecewise_eq_of_mem _ _ _ hi, Matrix.row]
        using ha i j
    · simpa only [c, B, if_neg hi, piecewise_eq_of_notMem _ _ _ hi, Matrix.row,
        pow_zero, OnGrid] using hy i j
  choose t ht using hentry
  let T : Matrix (Fin r) (Fin r) ℤ := Matrix.of t
  have hT : (T.map (fun x => (x : ℚ))).row = fun i => c i • B i := by
    funext i j
    exact (ht i j).symm
  have hprod : ∏ i, c i = (2:ℚ)^(b*s.card) := by
    unfold c
    rw [prod_ite_mem _ s (fun _ => (2:ℚ)^b), univ_inter, prod_const, pow_mul]
  refine ⟨T.det, ?_⟩
  rw [Int.cast_det]
  let f := (Matrix.detRowAlternating (n := Fin r) (R := ℚ)).toMultilinearMap
  change (2:ℚ)^(b*s.card) * f B = f (T.map (fun x => (x:ℚ))).row
  rw [hT, f.map_smul_univ, hprod, smul_eq_mul]

private theorem add_grid {r M b : ℕ} (A Y : Matrix (Fin r) (Fin r) ℚ)
    (ha : ∀ i j, OnGrid b (A i j)) (hy : ∀ i j, OnGrid 0 (Y i j))
    (hdep : ∀ s : Finset (Fin r), (Matrix.of (s.piecewise A.row Y.row)).det ≠ 0 → s.card ≤ M) :
    OnGrid (b*M) (A + Y).det := by
  let f := (Matrix.detRowAlternating (n := Fin r) (R := ℚ)).toMultilinearMap
  change OnGrid (b*M) (f (A.row + Y.row))
  rw [f.map_add_univ]
  apply grid_sum
  intro s
  change OnGrid (b*M) (Matrix.of (s.piecewise A.row Y.row)).det
  by_cases h : (Matrix.of (s.piecewise A.row Y.row)).det = 0
  · exact ⟨0, by rw [h, mul_zero, Int.cast_zero]⟩
  · exact grid_enlarge (mixed_grid A Y ha hy s) (Nat.mul_le_mul_left _ (hdep s h))

/-- A rank-M correction to an integral matrix spends at most M factors of
the common denominator in its determinant. -/
theorem minor_grid {r M b : ℕ} (E Z : Matrix (Fin r) (Fin r) ℚ)
    (hz : ∀ i j, OnGrid b (Z i j)) (hy : ∀ i j, OnGrid 0 (E i j + Z i j))
    (hr : Z.rank ≤ M) : OnGrid (b*M) E.det := by
  have ha (i j : Fin r) : OnGrid b ((-Z) i j) := by
    obtain ⟨z,h⟩ := hz i j
    exact ⟨-z, by rw [Matrix.neg_apply, mul_neg, h, Int.cast_neg]⟩
  have hr' : (-Z).rank ≤ M := by
    apply le_trans _ hr
    simpa only [neg_mul, one_mul] using
      Matrix.rank_mul_le_right (-1 : Matrix (Fin r) (Fin r) ℚ) Z
  have hsum : E = -Z + (E + Z) := by rw [add_comm E, neg_add_cancel_left]
  rw [hsum]
  refine add_grid (-Z) (E + Z) ha hy ?_
  intro s h
  let A := (-Z).submatrix (fun i : ↥s => i.val) (Equiv.refl _)
  have hi := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp
    (fun i : ↥s => i.val) Subtype.val_injective
  have heq : (fun i : ↥s => s.piecewise (-Z).row (E + Z).row i.val) = A.row := by
    funext i
    rw [piecewise_eq_of_mem _ _ _ i.property]
    rfl
  have hli : LinearIndependent ℚ A.row := heq ▸
    (show LinearIndependent ℚ (fun i : ↥s => s.piecewise (-Z).row (E + Z).row i.val) from hi)
  rw [← Fintype.card_coe, ← hli.rank_matrix]
  exact le_trans (Matrix.rank_submatrix_le _ _ _) hr'

end Discovery.Review
