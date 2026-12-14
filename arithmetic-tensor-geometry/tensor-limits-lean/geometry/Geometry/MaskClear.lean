import Geometry.ErrorMinor

/-! Clearing determinants on a general rational grid. Each nonzero term in
the mixed row expansion uses at most M rows with denominator D. -/
namespace TensorLimits.ErrorMinor
open Matrix Finset
open scoped Classical

private lemma denominator_mixed {D j : ℕ}
    (A : Matrix (Fin j) (Fin j) ℤ) (Z : Matrix (Fin j) (Fin j) ℚ)
    (S : Finset (Fin j)) (hz : ∀ i k, ∃ z : ℤ, (D:ℚ) * Z i k = z) :
    ∃ z : ℤ, (D:ℚ)^S.card * (mixed A Z S).det = z := by
  let c : Fin j → ℚ := fun i => if i ∈ S then D else 1
  have hc : (∏ i, c i) = (D:ℚ)^S.card := by simp [c]
  have hg : ∀ i k, ∃ z : ℤ, c i * mixed A Z S i k = z := by
    intro i k
    by_cases hi : i ∈ S
    · obtain ⟨z,he⟩ := hz i k
      exact ⟨-z,by simp [c,mixed,Finset.piecewise,hi,he]⟩
    · exact ⟨A i k,by simp [c,mixed,Finset.piecewise,hi,embed]⟩
  choose z h using hg
  let B : Matrix (Fin j) (Fin j) ℤ := Matrix.of z
  refine ⟨B.det,?_⟩
  rw [← hc,← det_mul_column]
  have hm : Matrix.of (fun i k => c i * mixed A Z S i k) = embed B := by
    ext i k
    exact h i k
  rw [hm]
  exact ((Int.castRingHom ℚ).map_det B).symm

theorem denominator_det {D M j : ℕ} (A : Matrix (Fin j) (Fin j) ℤ)
    (Z : Matrix (Fin j) (Fin j) ℚ)
    (hz : ∀ i k, ∃ z : ℤ, (D:ℚ) * Z i k = z) (hr : rowRank Z ≤ M) :
    ∃ z : ℤ, (D:ℚ)^M * (embed A - Z).det = z := by
  have hh : ∀ S : Finset (Fin j), ∃ z : ℤ, (D:ℚ)^M * (mixed A Z S).det = z := by
    intro S
    by_cases hd : (mixed A Z S).det = 0
    · exact ⟨0,by rw [hd,mul_zero,Int.cast_zero]⟩
    obtain ⟨m,hm⟩ := denominator_mixed A Z S hz
    have hle := (card_bound A Z S hd).trans hr
    refine ⟨(D:ℤ)^(M-S.card)*m,?_⟩
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,← hm,← mul_assoc,← pow_add,
      Nat.sub_add_cancel hle]
  choose z h using hh
  refine ⟨∑ S, z S,?_⟩
  rw [expand,Finset.mul_sum,Int.cast_sum]
  exact sum_congr rfl (fun S _ => h S)

end TensorLimits.ErrorMinor
