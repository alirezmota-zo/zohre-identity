import Discovery.Breakpoint

/-!
# Packing a finite Laurent sum onto a dyadic grid

If the weight at exponent zero has the desired residue, positive powers
contribute to the divisible error and negative powers to the small error.
-/

namespace Discovery.Review
open Discovery.ArithmeticBlock Finset

private theorem split_unit {H q : ℕ} (hq : q ≤ H) (e : ℤ) :
    ∃ (t : ℤ) (s : ℚ), (if e = 0 then (1:ℚ) else 0) =
      (2:ℚ)^((H:ℤ)*e) + (2:ℚ)^q * (t:ℚ) + s ∧ |s| ≤ ((2:ℚ)^H)⁻¹ := by
  rcases lt_trichotomy e 0 with hn | hz | hp
  · refine ⟨0, -(2:ℚ)^((H:ℤ)*e), by simp [hn.ne], ?_⟩
    rw [abs_neg, abs_of_pos (by positivity : (0:ℚ) < 2^((H:ℤ)*e)),
      ← zpow_natCast (2:ℚ) H, ← zpow_neg]
    apply zpow_le_zpow_right₀ (by norm_num)
    simpa using mul_le_mul_of_nonneg_left (show e ≤ -1 by omega)
      (show 0 ≤ (H:ℤ) by omega)
  · exact ⟨0, 0, by simp [hz], by simp only [abs_zero]; positivity⟩
  · have hqe : (q:ℤ) ≤ (H:ℤ)*e := by
      apply le_trans (show (q:ℤ) ≤ H by omega)
      simpa using mul_le_mul_of_nonneg_left (show 1 ≤ e by omega)
        (show 0 ≤ (H:ℤ) by omega)
    obtain ⟨t, ht⟩ := divisible_neg_zpow hqe
    refine ⟨t, 0, ?_, by simp only [abs_zero]; positivity⟩
    rw [← ht, if_neg hp.ne', add_neg_cancel, add_zero]

private theorem weighted_grid {ι : Type*} [Fintype ι] {H D : ℕ}
    (w : ι → ℕ) (e : ι → ℤ) (he : ∀ i, -(D:ℤ) ≤ e i) :
    OnGrid (H*D) (∑ i, (w i:ℚ) * (2:ℚ)^((H:ℤ)*e i)) := by
  have hgrid (i : ι) : OnGrid (H*D) ((2:ℚ)^((H:ℤ)*e i)) := by
    apply onGrid_zpow
    simpa only [Nat.cast_mul, mul_neg] using
      mul_le_mul_of_nonneg_left (he i) (Int.natCast_nonneg H)
  choose t ht using hgrid
  refine ⟨∑ i, (w i:ℤ)*t i, ?_⟩
  rw [mul_sum, Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul, Int.cast_natCast, ← ht, mul_left_comm]

private theorem weighted_bound {ι : Type*} [Fintype ι] {h H : ℕ}
    (w : ι → ℕ) (s : ι → ℚ) (hh : h ≤ H) (hw : ∑ i, w i ≤ 2^(H-h))
    (hs : ∀ i, |s i| ≤ ((2:ℚ)^H)⁻¹) :
    |∑ i, (w i:ℚ)*s i| ≤ ((2:ℚ)^h)⁻¹ := by
  calc
    _ ≤ ∑ i, |(w i:ℚ)*s i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (w i:ℚ)*((2:ℚ)^H)⁻¹ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hs i) (Nat.cast_nonneg _)
    _ ≤ (2:ℚ)^(H-h)*((2:ℚ)^H)⁻¹ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)
    _ = _ := by
      rw [← div_eq_mul_inv, div_eq_iff (by positivity : (2:ℚ)^H ≠ 0)]
      conv_rhs => rhs; rw [← Nat.add_sub_of_le hh, pow_add]
      rw [inv_mul_cancel_left₀ (by positivity)]

/-- Pack nonnegative integral weights into one rational number. The total
weight controls the small tail, even if several indices share one exponent. -/
theorem pack {ι : Type*} [Fintype ι] {H D q h : ℕ} (w : ι → ℕ) (e : ι → ℤ)
    (a g : ℤ) (he : ∀ i, -(D:ℤ) ≤ e i) (hq : q ≤ H) (hh : h ≤ H)
    (hw : ∑ i, w i ≤ 2^(H-h))
    (hc : (∑ i, if e i = 0 then (w i:ℤ) else 0) = a + 2^q*g) :
    let Z := ∑ i, (w i:ℚ) * (2:ℚ)^((H:ℤ) * e i)
    ∃ G E : ℚ, (a:ℚ) = Z + G + E ∧ OnGrid (H*D) Z ∧
      Divisible q G ∧ |E| ≤ ((2:ℚ)^h)⁻¹ := by
  choose t s ht hs using fun i => split_unit hq (e i)
  let u := ∑ i, (w i:ℤ)*t i
  refine ⟨(2:ℚ)^q * ((u-g:ℤ):ℚ), ∑ i, (w i:ℚ)*s i, ?_,
    weighted_grid w e he, ⟨u-g,rfl⟩, weighted_bound w s hh hw hs⟩
  have heq (i : ι) : (((if e i = 0 then (w i:ℤ) else 0) : ℤ):ℚ) =
      (w i:ℚ) * (2:ℚ)^((H:ℤ)*e i) + (2:ℚ)^q * (((w i:ℤ)*t i:ℤ):ℚ) + (w i:ℚ)*s i := by
    have hi := congrArg ((w i:ℚ) * ·) (ht i)
    dsimp only at hi
    rw [mul_add, mul_add, mul_left_comm _ ((2:ℚ)^q) _] at hi
    simpa only [Int.cast_ite, Int.cast_zero, Int.cast_natCast, Int.cast_mul,
      mul_ite, mul_one, mul_zero] using hi
  have hsum := sum_congr (rfl : (univ : Finset ι) = univ) (fun i _ => heq i)
  rw [← Int.cast_sum, hc, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← Int.cast_sum] at hsum
  dsimp only [u]
  rw [Int.cast_sub]
  linarith only [hsum]

end Discovery.Review
