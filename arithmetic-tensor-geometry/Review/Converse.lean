import Review.Slice
import Review.Minor
import Review.Gram
import Review.Size
import Review.MatrixSchedule
import Discovery.Boundary

/-!
# A finite converse with a pointwise error bound
Here k = d+1. The proof tests a minor of the small error on an identity
slice. It is independent of an external cut theorem and of graph estimates.
-/
namespace Discovery.Review
open ArithmeticBlock Alphabet Rate Filter Topology

/-- Exact integer form of bM ≥ (2^n−M)(q+(k−1/2)n) when M < 2^n.
The difference on naturals is truncated at zero. -/
theorem finite_converse {n d M b q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (H : Wireless n d M b q) :
    (2*q + (2*d+1)*n)*(2^n-M) ≤ 2*(b*M) := by
  by_cases hm : M < 2^n
  · obtain ⟨r, hlow, hupp, E, Z, hne, he, hz, hy, hr⟩ := slice hd hq H hm
    apply sharp_exponent hlow
    exact size_bound E hupp hne (minor_grid E Z hz hy hr) he (gram_bound E)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hm), mul_zero]
    exact Nat.zero_le _

/-- With fewer products than labels, even exact equality of the two
log budgets to n is impossible for positive n. -/
theorem strict_budget {n d M b q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hn : 0 < n) (hm : M < 2^n) (H : Wireless n d M b q) :
    q*2^n < M*(q+b) := strict_exponent hn hm (finite_converse hd hq H)

/-- Every split with r < n fails at the exact budget, for any modulus. -/
theorem exact_budget_fails {n d r q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : r < n) :
    ¬ Wireless n d (2^r) (q * (2^(n-r)-1)) q := by
  intro H
  have hm : (2:ℕ)^r < 2^n := Nat.pow_lt_pow_right (by decide) hr
  have hs := strict_budget hd hq (by omega) hm H
  have hid : q + q*(2^(n-r)-1) = q*2^(n-r) := by
    have ha : 1 ≤ 2^(n-r) := Nat.one_le_two_pow
    rw [Nat.mul_sub, mul_one, Nat.add_sub_of_le (by simpa using Nat.mul_le_mul_left q ha)]
  rw [hid, mul_left_comm, ← pow_add, Nat.add_sub_of_le hr.le] at hs
  exact (lt_irrefl _ hs)

/-- Two opposite choices of precision with the same number of products. -/
theorem paired_schedules {n k r q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hr : r < n)
    (hn : Boundary.extra k n ≤ n) :
    (¬ Wireless n (k-1) (2^r) (q * (2^(n-r)-1)) q) ∧
    Wireless n (k-1) (2^r) (Boundary.places k n r q) q :=
  ⟨exact_budget_fails (by omega) hq hr, Boundary.split hk hn r q hr.le hq⟩

/-- A finite necessary logarithmic budget for all M, including M ≥ 2^n. -/
theorem log_budget {n d M b q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hn : 0 < n) (hm : 0 < M) (H : Wireless n d M b q) :
    (n:ℝ) ≤ bits M + discount b q := by
  have hb : q * 2^n ≤ M * (q+b) := by
    rcases lt_or_ge M (2^n) with h | h
    · exact (strict_budget hd hq hn h H).le
    · rw [mul_comm q]
      exact Nat.mul_le_mul h (by omega)
  have hb' : (q:ℝ) * 2^n ≤ M * ((q:ℝ)+b) := by exact_mod_cast hb
  have hx : (2:ℝ)^n ≤ M * (1 + (b:ℝ)/q) := by
    rw [← div_self (by positivity : (q:ℝ) ≠ 0), ← add_div, ← mul_div_assoc]
    rw [le_div_iff₀ (by positivity : (0:ℝ)<q), mul_comm]
    exact hb'
  have hh : bits ((2:ℝ)^n) ≤ bits (M * (1+(b:ℝ)/q)) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hx)
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  rw [bits_two_pow] at hh
  unfold bits at hh
  rw [Real.log_mul (by positivity) (by positivity), add_div] at hh
  exact hh

/-- Rates whose sum is below one eventually exclude every wireless
representation in this model. All hypotheses concern only the parameters. -/
theorem eventual_impossible {k : ℕ} {M b q : ℕ → ℕ} {ρ σ : ℝ}
    (hk : 2 ≤ k)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (hy : Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 σ))
    (hdeficit : ρ + σ < 1)
    (hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ q n ∧ 0 < M n) :
    ∀ᶠ n : ℕ in atTop, ¬ Wireless n (k-1) (M n) (b n) (q n) := by
  filter_upwards [(hm.add hy).eventually (gt_mem_nhds hdeficit), hpos,
    eventually_gt_atTop (0:ℕ)] with n h hn hp
  intro HW
  have ht := log_budget (by omega : 1 ≤ k-1) hn.1 hp hn.2 HW
  change bits (M n) / n + discount (b n) (q n) / n < 1 at h
  rw [← add_div, div_lt_one (by positivity : (0:ℝ)<n)] at h
  exact (not_lt_of_ge ht) h

/-- Uniform over the entire range with any saving in the number of products. -/
theorem uniform_lower {n d M b q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hm : M < 2^n) (H : Wireless n d M b q) :
    2^n * (q+n) ≤ 2*(b*M) := by
  have hb : q+(d+1)*n ≤ b := by
    by_contra! h
    exact (not_le_of_gt hm) (Breakpoint.below hd hq h H)
  have h0 : q + n ≤ b := by nlinarith
  have h1 := Nat.mul_le_mul_right M h0
  have h2 := finite_converse hd hq H
  have h3 : 2*(q+n) ≤ 2*q + (2*d+1)*n := by nlinarith
  have h4 := (Nat.mul_le_mul_right (2^n-M) h3).trans h2
  have h5 : (q+n)*(2^n-M) ≤ b*M := by nlinarith only [h4]
  calc
    _ = (q+n)*(M+(2^n-M)) := by rw [Nat.add_sub_of_le hm.le, mul_comm]
    _ ≤ _ := by rw [Nat.mul_add]; omega

end Discovery.Review
