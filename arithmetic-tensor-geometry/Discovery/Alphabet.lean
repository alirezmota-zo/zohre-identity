import Discovery.Rate
import Discovery.ArithmeticBlock
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# From the digit sphere to the finite upper bound

The integer alphabet estimate is converted to binary logarithms with an
explicit order-dependent constant. The floor in the cost calculation is
identified with the natural-number budget in the dyadic construction.
-/

namespace Discovery.Alphabet

open Discovery.Rate Discovery.ArithmeticBlock

noncomputable section

/-- Coefficient in the square-root loss for a k-site arithmetic alphabet. -/
def sphereLoss (k : ℕ) : ℝ := (Nat.clog 2 k : ℝ) + 6

theorem sphereLoss_nonneg (k : ℕ) : 0 ≤ sphereLoss k := by
  unfold sphereLoss
  positivity

private theorem monotone_bits {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    bits x ≤ bits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

private theorem bits_pow_mul (m g : ℕ) (hg : 0 < g) :
    bits ((2:ℝ)^m * g) = m + bits g := by
  have hpos : 0 < (g:ℝ) := by positivity
  calc
    _ = bits ((2:ℝ)^m) + bits g := by
      unfold bits
      rw [Real.log_mul (by positivity) hpos.ne', add_div]
    _ = _ := by rw [bits_two_pow]

/-- Logarithmic form of the integer counting bound from the digit sphere. -/
theorem log_size {B s K g : ℕ} (hlo : 2^(s^2) ≤ B)
    (hsize : B ≤ 2^((K+5)*s+1) * g) :
    0 < g ∧ bits B - ((K:ℝ)+6) * Real.sqrt (1+bits B) ≤ bits g := by
  have hp : 0 < B := lt_of_lt_of_le (by positivity) hlo
  have hg : 0 < g := by
    by_contra! he
    have hzero : g = 0 := by omega
    rw [hzero, mul_zero] at hsize
    omega
  have hsq : (s:ℝ)^2 ≤ bits B := by
    have h := monotone_bits (by positivity : 0 < (2:ℝ)^(s^2))
      (show (2:ℝ)^(s^2) ≤ B by exact_mod_cast hlo)
    rw [bits_two_pow] at h
    exact_mod_cast h
  have sr : (s:ℝ) ≤ Real.sqrt (1+bits B) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have h1 : 1 ≤ Real.sqrt (1+bits B) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (s:ℝ)])
  have hbits := monotone_bits (by positivity : 0 < (B:ℝ))
    (show (B:ℝ) ≤ (2:ℝ)^((K+5)*s+1) * g by exact_mod_cast hsize)
  rw [bits_pow_mul _ _ hg] at hbits
  push_cast at hbits
  refine ⟨hg, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left sr (by positivity : 0 ≤ (K:ℝ)+5)
  linarith only [hmul, h1, hbits]

/-- Every positive cap admits a nonempty average-free alphabet with the
explicit square-root loss. The case B = 1 is included. -/
theorem exists_large_code {B k : ℕ} (hk : 2 ≤ k) (hB : 0 < B) :
    ∃ (g : ℕ) (a : Fin g → ℕ), 0 < g ∧ AverageFree (k-1) a ∧
      (∀ z, a z < B) ∧ bits B - sphereLoss k * Real.sqrt (1+bits B) ≤ bits g := by
  let s := Nat.sqrt (Nat.log 2 B)
  have hlo : 2^(s^2) ≤ B := Nat.pow_le_of_le_log hB.ne' (Nat.sqrt_le' _)
  have hhi : B < 2^((s+1)^2) :=
    Nat.lt_pow_of_log_lt (by decide : 1 < 2) (Nat.lt_succ_sqrt' _)
  have hd : k - 1 + 1 ≤ 2^(Nat.clog 2 k) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.le_pow_clog (by decide) _
  obtain ⟨g, a, hf, hu, hsize⟩ := alphabet_rate hd hlo hhi
  obtain ⟨hg, hlog⟩ := log_size hlo hsize
  exact ⟨g, a, hg, hf, hu, hlog⟩

theorem positive_cap (n k b q : ℕ) : 0 < alphabet n k b q := by
  unfold alphabet
  exact lt_min (by positivity) (by omega)

/-- The floor in the logarithmic construction satisfies the integer
denominator budget required by the pointwise arithmetic proof. -/
theorem cap_budget (n k b q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    (q+k*n) * ((k-1) * (alphabet n k b q - 1)) ≤ b := by
  let L := (k-1)*(q+k*n)
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hc : ((k:ℝ) - 1) * (q+(k:ℝ)*n) = (L:ℝ) := by
    unfold L
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    rfl
  have hle : alphabet n k b q - 1 ≤ ⌊(b:ℝ) / L⌋₊ := by
    unfold alphabet
    rw [hc]
    have h := min_le_right (2^(2*n)) (1 + ⌊(b:ℝ)/L⌋₊)
    omega
  have hcast : ((↑(alphabet n k b q - 1 : ℕ)) : ℝ) ≤ (b:ℝ) / L :=
    le_trans (Nat.cast_le.mpr hle) (Nat.floor_le (by positivity))
  have hmul : (alphabet n k b q - 1) * L ≤ b := by
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < (L:ℝ))).mp hcast
  convert hmul using 1
  unfold L
  ring

/-- Finite upper bound using a constructed alphabet. The copying hypothesis
applies to the precise rounded number of exact labels needed by the block. -/
theorem upper_with_copying {n k M b q P : ℕ} {D τ C : ℝ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) (hM : 0 < M) (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (hP : P = ⌈(2:ℝ)^n / min (M:ℝ) ((2:ℝ)^n)⌉₊)
    (hcopy : ∀ (g : ℕ) (a : Fin g → ℕ) (r : ℕ),
        0 < g → AverageFree (k-1) a → (∀ z, a z < alphabet n k b q) →
        r = ⌈(P:ℝ)/g⌉₊ → C ≤ τ * bits r + D * Real.sqrt (1+bits r)) :
    C ≤ τ * max ((n:ℝ)-bits M-discount b q) 0 +
      (τ * (alphabetLoss k + 2*sphereLoss k+2) + 2*D) * Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨g, a, hg, hf, hu, hset⟩ := exists_large_code hk (positive_cap n k b q)
  exact upper_of_construction hk hq hM hg (sphereLoss_nonneg k) hD hτ hP rfl hset
    (hcopy g a _ hg hf hu rfl)

open Filter Topology

/-- Convenience name for the natural ceiling used to split the labels. -/
def blockSize (n M : ℕ) : ℕ := ⌈(2:ℝ)^n / min (M:ℝ) ((2:ℝ)^n)⌉₊

/-- With the finite cut estimate and the exact-copying upper estimate, no
additional alphabet-size assumptions are needed to obtain the rate. -/
theorem rate_with_copying {C : ℕ → ℝ} {M b q : ℕ → ℕ}
    {k : ℕ} {τ ρ σ D : ℝ} (hk : 2 ≤ k)
    (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (hy : Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 σ))
    (lo : ∀ᶠ n : ℕ in atTop, τ * max ((n:ℝ) - bits (M n) - discount (b n) (q n)
      - 6 * k - bits k) 0 ≤ C n)
    (hcopy : ∀ᶠ n : ℕ in atTop, 1 ≤ q n ∧ 0 < M n ∧
      ∀ (g : ℕ) (a : Fin g → ℕ) (r : ℕ),
        0 < g → AverageFree (k-1) a → (∀ z, a z < alphabet n k (b n) (q n)) →
        r = ⌈(blockSize n (M n):ℝ)/g⌉₊ →
        C n ≤ τ * bits r + D * Real.sqrt (1+bits r)) :
    Tendsto (normalized C) atTop (𝓝 (τ * max (1 - ρ - σ) 0)) := by
  apply network_rate_of_construction hk hτ (sphereLoss_nonneg k) hD hm hy lo
  filter_upwards [hcopy] with n h
  obtain ⟨g, a, hg, hf, hu, hset⟩ := exists_large_code hk (positive_cap n k (b n) (q n))
  exact ⟨h.1, h.2.1, blockSize n (M n), g, _, hg, rfl, rfl, hset,
    h.2.2 g a _ hg hf hu rfl⟩

end
end Discovery.Alphabet
