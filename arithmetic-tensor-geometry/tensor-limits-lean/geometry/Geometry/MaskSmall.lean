import Geometry.ErrorMinor

/-!
# Real minor obstruction for the large-modulus case of Theorem 7.1

Rows of a matrix bounded entrywise by 2/w have squared norm at most
1/w once 4j ≤ w. A nonzero determinant with known denominator D
therefore forces D² ≥ w^j.
-/
namespace TensorLimits.ErrorMinor
open Matrix Finset

theorem small_det_two {j : ℕ} {w : ℝ} (E : Matrix (Fin j) (Fin j) ℚ)
    (hw : 0 < w) (hj : 4*(j:ℝ) ≤ w) (he : ∀ i k, |(E i k : ℝ)| ≤ 2/w) :
    |(E.det : ℝ)| ≤ Real.sqrt (1/w)^j := by
  let R := E.map (Rat.castHom ℝ)
  have hd : (E.det : ℝ) = R.det := (Rat.castHom ℝ).map_det E
  rw [hd]
  apply LocalSelection.hadamard_rows R (Real.sqrt_nonneg _)
  intro i
  rw [Real.sq_sqrt (by positivity)]
  calc
    R i ⬝ᵥ R i ≤ ∑ _k : Fin j, (2/w)^2 := by
      apply sum_le_sum
      intro k _
      change (E i k : ℝ) * (E i k : ℝ) ≤ _
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he i k) _
    _ = j * (2/w)^2 := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ 1/w := by
      field_simp
      linarith

theorem small_vanish {D j : ℕ} {w : ℝ} (E : Matrix (Fin j) (Fin j) ℚ)
    (hD : 0 < D) (hw : 0 < w) (hj : 4*(j:ℝ) ≤ w)
    (he : ∀ i k, |(E i k : ℝ)| ≤ 2/w)
    (hz : ∃ z : ℤ, (D:ℚ) * E.det = z) (hgap : (D:ℝ)^2 < w^j) :
    E.det = 0 := by
  obtain ⟨z,hz'⟩ := hz
  have hze : (D:ℝ)*(E.det : ℝ) = z := by exact_mod_cast hz'
  have hsmall := small_det_two E hw hj he
  have hlt : (D:ℝ) * Real.sqrt (1/w)^j < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [one_pow,mul_pow,← pow_mul,Nat.mul_comm j 2,
      pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity),one_div,inv_pow,← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr hgap
  have ha : |(z:ℝ)| < 1 := by
    rw [← hze,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ D)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsmall (by positivity)) hlt
  have hz0 : z = 0 := by
    have hh : |z| < 1 := by exact_mod_cast ha
    obtain ⟨hl,hu⟩ := abs_lt.mp hh
    omega
  rw [hz0,Int.cast_zero] at hz'
  exact (mul_eq_zero.mp hz').resolve_left (by positivity)

end TensorLimits.ErrorMinor
