import Discovery.Breakpoint

/-! A determinant with an integral multiple and small entries.
    All exponents here are natural numbers. The factor two clears the
    half from the row bound in Hadamard's inequality. -/
namespace Discovery.Review
open ArithmeticBlock Finset

theorem size_bound {r n h B : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (hr : r ≤ 2^n) (hne : A.det ≠ 0) (hg : OnGrid B A.det)
    (he : ∀ i j, |A i j| ≤ ((2:ℚ)^h)⁻¹)
    (had : A.det ^ 2 ≤ ∏ i, ∑ j, A i j ^ 2) :
    2*h*r ≤ 2*B + n*r := by
  obtain ⟨z,hz⟩ := hg
  have hz0 : z ≠ 0 := by
    intro heq
    rw [heq, Int.cast_zero] at hz
    exact hne ((mul_eq_zero.mp hz).resolve_left (by positivity))
  have hz1 : (1:ℚ) ≤ |(z:ℚ)| := by exact_mod_cast Int.one_le_abs hz0
  have hlo : (1:ℚ) ≤ (2:ℚ)^(2*B) * A.det^2 := by
    rw [mul_comm 2 B, pow_mul, ← mul_pow, hz, ← sq_abs]
    exact one_le_pow₀ hz1
  have hrow (i : Fin r) :
      (∑ j, A i j ^ 2) ≤ (2:ℚ)^n * (((2:ℚ)^h)⁻¹)^2 := by
    calc
      _ ≤ ∑ _j : Fin r, (((2:ℚ)^h)⁻¹)^2 := by
        apply sum_le_sum
        intro j _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (he i j) _
      _ = (r:ℚ) * (((2:ℚ)^h)⁻¹)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (sq_nonneg _)
  have hu : A.det^2 ≤ ((2:ℚ)^n * (((2:ℚ)^h)⁻¹)^2)^r := by
    apply le_trans had
    simpa using (prod_le_prod (s := univ) (fun i _ =>
      sum_nonneg (fun j _ => sq_nonneg (A i j))) (fun i _ => hrow i))
  have H := hlo.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mul_pow, ← pow_mul, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← mul_assoc,
      ← pow_add, ← div_eq_mul_inv, one_le_div (by positivity)] at H
  rw [← mul_assoc h 2 r, mul_comm h 2] at H
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp H

theorem sharp_exponent {n d q b M r : ℕ} (hr : 2^n ≤ M+r)
    (h : 2*(q+(d+1)*n)*r ≤ 2*(b*M) + n*r) :
    (2*q + (2*d+1)*n)*(2^n-M) ≤ 2*(b*M) := by
  apply le_trans (Nat.mul_le_mul_left _ (show 2^n-M ≤ r by omega))
  nlinarith only [h]

theorem strict_exponent {n d q b M : ℕ} (hn : 0 < n) (hm : M < 2^n)
    (h : (2*q + (2*d+1)*n)*(2^n-M) ≤ 2*(b*M)) :
    q*2^n < M*(q+b) := by
  have hx : 0 < (2*d+1)*n*(2^n-M) := by have : 0 < 2^n-M := by omega
                                        positivity
  have hy : q*(2^n-M) = q*2^n - q*M := Nat.mul_sub _ _ _
  have hz : q*M ≤ q*2^n := Nat.mul_le_mul_left q hm.le
  have hw : q*(2^n-M) + q*M = q*2^n := by omega
  nlinarith only [h, hw, hx]

end Discovery.Review
