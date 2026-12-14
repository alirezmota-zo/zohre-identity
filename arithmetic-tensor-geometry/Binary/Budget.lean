import Discovery.Rate

/-!
# The logarithmic precision window

The two integer bounds imply explicit additive constants, uniformly in
the modulus, number of labels and number of products.
-/

namespace Discovery.Binary
open Rate

private theorem bits_mono_pos {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : bits x ≤ bits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_nonneg (by norm_num))

private theorem bits_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x*y) = bits x + bits y := by
  unfold bits
  rw [Real.log_mul hx.ne' hy.ne', add_div]

/-- The additive error in the combined budget lies in [−1, log₂(A+1)]. -/
theorem budget_window {N n q M b A : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M ≤ N)
    (lo : N*(q+n) ≤ 2*(b*M)) (hi : b*M ≤ A*N*(q+n)) :
    bits N + bits (1+(n:ℝ)/q) - 1 ≤ bits M + discount b q ∧
    bits M + discount b q ≤ bits N + bits (1+(n:ℝ)/q) + bits ((A:ℝ)+1) := by
  have hN : 0 < N := lt_of_lt_of_le hm hM
  have hq' : (0:ℝ) < q := by positivity
  have hm' : (0:ℝ) < M := by positivity
  have lo' : (N:ℝ) * (q+(n:ℝ)) ≤ 2*(b*(M:ℝ)) := by exact_mod_cast lo
  have hi' : (b:ℝ)*M ≤ A*(N:ℝ)*(q+(n:ℝ)) := by exact_mod_cast hi
  have hmN : (M:ℝ) ≤ N := by exact_mod_cast hM
  have low : (N:ℝ) * (1+(n:ℝ)/q) ≤ 2 * (M * (1+(b:ℝ)/q)) := by
    field_simp
    linarith only [lo', mul_nonneg hm'.le hq'.le]
  have high : (M:ℝ) * (1+(b:ℝ)/q) ≤ N * (1+(n:ℝ)/q) * ((A:ℝ)+1) := by
    field_simp
    linarith only [hi', mul_le_mul_of_nonneg_right hmN hq'.le,
      show 0 ≤ (N:ℝ)*n by positivity]
  have hl := bits_mono_pos (by positivity) low
  have hu := bits_mono_pos (by positivity) high
  have htwo : bits 2 = 1 := by simpa using bits_two_pow 1
  rw [bits_mul_pos (by positivity) (by positivity),
      bits_mul_pos (by positivity) (by positivity), htwo,
      bits_mul_pos (by positivity) (by positivity)] at hl
  rw [bits_mul_pos (by positivity) (by positivity),
      bits_mul_pos (by positivity) (by positivity),
      bits_mul_pos (by positivity) (by positivity)] at hu
  unfold discount
  exact ⟨by linarith only [hl], hu⟩

end Discovery.Binary
