import Discovery.Wireless

/-!
# Zero wires on the boundary

Every split of the n bits between the log of the number of summands
and the log of the precision allowance works with the same sublinear excess.
There is no rank or graph estimate in these statements.
-/

namespace Discovery.Boundary
open Rate Alphabet Filter Topology
noncomputable section

def overhead (k : ℕ) : ℝ := alphabetLoss k + 2 * sphereLoss k

def extra (k n : ℕ) : ℕ := ⌈overhead k * Real.sqrt ((n:ℝ)+1)⌉₊

def places (k n r q : ℕ) : ℕ := q * (2^(n-r+extra k n) - 1)

theorem overhead_nonneg (k : ℕ) : 0 ≤ overhead k :=
  add_nonneg (alphabetLoss_nonneg k) (mul_nonneg (by norm_num) (sphereLoss_nonneg k))

/-- A finite threshold, without an assumption that either rate converges. -/
theorem finite_zero {k n b q M : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hm : 0 < M)
    (enough : (n:ℝ) + overhead k * Real.sqrt ((n:ℝ)+1) ≤
        bits M + min (2*(n:ℝ)) (discount b q)) :
    Wireless n (k-1) M b q := by
  obtain ⟨g,a,hg,hf,hu,hs⟩ := exists_large_code hk (positive_cap n k b q)
  obtain ⟨hz,hz'⟩ := alphabet_estimate n k b q hk hq
  have hroot : Real.sqrt (1 + bits (alphabet n k b q)) ≤ 2*Real.sqrt ((n:ℝ)+1) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hprod : (n:ℝ) ≤ bits M + bits g := by
    unfold overhead at enough
    linarith only [mul_le_mul_of_nonneg_left hroot (sphereLoss_nonneg k), enough, hz, hs]
  apply wireless_of_capacity hk hq hf hu
  have he : bits ((2:ℝ)^n) ≤ bits ((M:ℝ) * g) := by
    rw [bits_two_pow]
    unfold bits
    rw [Real.log_mul (by positivity) (by positivity), add_div]
    exact hprod
  have hlog := (div_le_div_iff_of_pos_right
    (Real.log_pos (by norm_num : (1:ℝ)<2))).mp he
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog

theorem discount_places {k n r q : ℕ} (hq : 1 ≤ q) :
    discount (places k n r q) q = ((n-r+extra k n : ℕ) : ℝ) := by
  have h : 1 ≤ 2^(n-r+extra k n) := Nat.one_le_two_pow
  unfold discount places
  rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by positivity : (q:ℝ) ≠ 0), add_sub_cancel, bits_two_pow]

theorem budget {k n r q : ℕ} (hr : r ≤ n) (hq : 1 ≤ q) :
    bits ((2:ℝ)^r) + discount (places k n r q) q = (n:ℝ) + extra k n := by
  rw [bits_two_pow, discount_places hq, Nat.cast_add, Nat.cast_sub hr]
  ring

/-- Any split r = 0,...,n works. The same slack covers every q ≥ 1. -/
theorem split {k n : ℕ} (hk : 2 ≤ k) (hn : extra k n ≤ n)
    (r q : ℕ) (hr : r ≤ n) (hq : 1 ≤ q) :
    Wireless n (k-1) (2^r) (places k n r q) q := by
  apply finite_zero hk hq (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat, min_eq_right]
  · rw [budget hr hq]
    exact add_le_add_right (Nat.le_ceil _) _
  · rw [discount_places hq]
    exact_mod_cast (show n-r+extra k n ≤ 2*n by omega)

theorem extra_sublinear (k : ℕ) :
    Tendsto (normalized (fun n => (extra k n : ℝ))) atTop (𝓝 0) := by
  have h := (sqrt_sublinear (overhead k)).add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) h ?_ ?_
  · filter_upwards with n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards with n
    unfold normalized
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one
      (mul_nonneg (overhead_nonneg k) (Real.sqrt_nonneg _))).le (Nat.cast_nonneg n)

/-- The universal critical-rate schedule. Only k is fixed. -/
theorem boundary (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (r q : ℕ), r ≤ n → 1 ≤ q →
      Wireless n (k-1) (2^r) (places k n r q) q := by
  filter_upwards [(extra_sublinear k).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1)), eventually_gt_atTop (0:ℕ)] with n h hn
  have ht : (extra k n:ℝ) < (n:ℝ) := (div_lt_one (by positivity : (0:ℝ)<n)).mp h
  exact split hk (by exact_mod_cast ht.le)

/-- Under any admissible choice of split and modulus, the combined rate is one. -/
theorem rate_one (k : ℕ) {r q : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, r n ≤ n ∧ 1 ≤ q n) :
    Tendsto (normalized fun n => bits ((2:ℝ)^(r n)) +
      discount (places k n (r n) (q n)) (q n)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add (extra_sublinear k)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with n hn hp
  unfold normalized
  dsimp only
  rw [budget (k := k) hn.1 hn.2, add_div, div_self (by positivity : (n:ℝ) ≠ 0)]

end
end Discovery.Boundary
