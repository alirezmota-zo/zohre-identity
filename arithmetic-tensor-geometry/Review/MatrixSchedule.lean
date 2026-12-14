import Discovery.Breakpoint

/-!
# A finite two-site construction

For two sites the equality defining an average-free alphabet contains just
one summand. All consecutive integer letters therefore work. The artificial
cap in the general construction cannot remove a needed letter, since the
number of labels is at most that cap.
-/

namespace Discovery.Review
open Alphabet ArithmeticBlock Rate

/-- If each of M products can represent a block of 1 + ⌊b/(q+2n)⌋ labels,
the two-site diagonal admits a wireless approximation for every finite n. -/
theorem matrix_schedule {n M b q : ℕ} (hq : 1 ≤ q)
    (hc : 2^n ≤ M * (1 + b / (q+2*n))) : Wireless n 1 M b q := by
  let g := min (2^n) (1 + b / (q+2*n))
  have hM : 1 ≤ M := by
    by_contra! h
    have hm : M = 0 := by omega
    simp [hm] at hc
  have hcap : 2^n ≤ M * g := by
    unfold g
    rcases le_total (2^n) (1 + b / (q+2*n)) with h | h
    · rw [min_eq_left h]
      simpa using Nat.mul_le_mul_right (2^n) hM
    · rwa [min_eq_right h]
  have hf : AverageFree 1 (fun z : Fin g => z.val) := by
    intro x y he i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    apply Fin.ext
    simpa using he
  refine wireless_of_capacity (k := 2) (by decide) hq hf ?_ hcap
  intro z
  have hz : z.val < min (2^n) (1 + b / (q+2*n)) := z.isLt
  obtain ⟨hz₁, hz₂⟩ := lt_min_iff.mp hz
  unfold alphabet
  apply lt_min
  · exact hz₁.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · norm_num
    have hpos : 0 < (q:ℝ) + 2 * n := by positivity
    have hd : b / (q + 2*n) ≤ ⌊(b:ℝ) / (q + 2*(n:ℝ))⌋₊ := by
      apply Nat.le_floor
      apply (le_div_iff₀ hpos).mpr
      exact_mod_cast Nat.div_mul_le_self b (q+2*n)
    omega

end Discovery.Review
