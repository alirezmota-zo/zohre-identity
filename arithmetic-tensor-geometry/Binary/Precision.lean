import Binary.Construction
import Binary.Converse
import Binary.Endpoint
import Binary.Order
import Binary.Budget

/-!
# Uniform precision for binary incidence tensors

The size N need not be a power of two. The parameter n may be any positive
bit length with N ≤ 2^n. The corollary for n = ⌈log₂ N⌉ needs no padding.
All terms in a representation use rational arithmetic. Invertibility
refers to the binary matrix over ZMod 2 and is only used in the converse.
-/

namespace Discovery.Binary
open Rate

def feasibleBits {N : ℕ} (A : Table N) (k n q M : ℕ) : Set ℕ :=
  {b | Wireless A n (k-1) M b q}

noncomputable def bMin {N : ℕ} (A : Table N) (k n q M : ℕ) : ℕ :=
  sInf (feasibleBits A k n q M)

noncomputable def minBudget {N : ℕ} (A : Table N) (k n q M : ℕ) : ℝ :=
  bits M + discount (bMin A k n q M) q

/-- The minimum is attained for every table, including singular tables. -/
theorem minimum_upper {N k n q M : ℕ} (A : Table N) (hN : N ≤ 2^n)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M ≤ N) :
    IsLeast (feasibleBits A k n q M) (bMin A k n q M) ∧
    bMin A k n q M * M ≤ Upper.safeConstant (k-1) * N * (q+n) := by
  obtain ⟨hw,hc⟩ := construction A hN hn (by omega : 1 ≤ k-1) hq hm hM
  have hp : precision N n (k-1) q M ∈ feasibleBits A k n q M := hw
  have he : (feasibleBits A k n q M).Nonempty := ⟨_, hp⟩
  exact ⟨⟨Nat.sInf_mem he, fun _ h => Nat.sInf_le h⟩,
    le_trans (Nat.mul_le_mul_right M (Nat.sInf_le hp)) hc⟩

/-- Both integer bounds and the logarithmic remainder for an arbitrary
invertible binary matrix. The bit length can be chosen independently. -/
theorem precision_window {N k n q M : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hN : N ≤ 2^n) (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hm : 1 ≤ M) (hM : M < N) :
    IsLeast (feasibleBits A k n q M) (bMin A k n q M) ∧
    N * (q+n) ≤ 2 * (bMin A k n q M * M) ∧
    bMin A k n q M * M ≤ Upper.safeConstant (k-1) * N * (q+n) ∧
    bits N + bits (1+(n:ℝ)/q) - 1 ≤ minBudget A k n q M ∧
    minBudget A k n q M ≤ bits N + bits (1+(n:ℝ)/q) +
      bits ((Upper.safeConstant (k-1):ℝ)+1) := by
  obtain ⟨hl,hb⟩ := minimum_upper A hN hk hn hq hm hM.le
  have hw : Wireless A n (k-1) M (bMin A k n q M) q := hl.1
  have lo := uniform_lower A ha hN (by omega : 1 ≤ k-1) hq hM hw
  exact ⟨hl,lo,hb,budget_window hq hm hM.le lo hb⟩

/-- Write the same precision estimate over the reals with denominators.
The displayed constant depends only on the arity k. -/
theorem real_window {N k n q M : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hN : N ≤ 2^n) (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hm : 1 ≤ M) (hM : M < N) :
    (N:ℝ) / (2*M) * (q+(n:ℝ)) ≤ (bMin A k n q M:ℝ) ∧
    (bMin A k n q M:ℝ) ≤ ((k:ℝ) + 2*(2*k+4)*(k-1)) * ((N:ℝ)/M) * (q+(n:ℝ)) := by
  obtain ⟨_,lo,hi,_⟩ := precision_window A ha hN hk hn hq hm hM
  have hl : (N:ℝ) * (q+(n:ℝ)) ≤ 2 * ((bMin A k n q M:ℝ)*M) := by exact_mod_cast lo
  have hu : (bMin A k n q M:ℝ)*M ≤ (Upper.safeConstant (k-1):ℝ) * N * (q+(n:ℝ)) := by
    exact_mod_cast hi
  have he : (Upper.safeConstant (k-1):ℝ) = (k:ℝ) + 2*(2*k+4)*(k-1) := by
    unfold Upper.safeConstant
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    rfl
  rw [he] at hu
  have hpos : 0 < (M:ℝ) := by positivity
  constructor
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hu]

/-- No power-of-two restriction. Use the least bit length for N labels. -/
theorem arbitrary_size {N k q M : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hk : 2 ≤ k) (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M < N) :
    let n := Nat.clog 2 N
    IsLeast (feasibleBits A k n q M) (bMin A k n q M) ∧
    (N:ℝ) / (2*M) * (q+(n:ℝ)) ≤ (bMin A k n q M:ℝ) ∧
    (bMin A k n q M:ℝ) ≤ ((k:ℝ) + 2*(2*k+4)*(k-1)) * ((N:ℝ)/M) * (q+(n:ℝ)) := by
  intro n
  have hN : N ≤ 2^n := Nat.le_pow_clog (by decide) _
  have hn : 1 ≤ n := Nat.clog_pos (by decide) (by omega)
  exact ⟨(minimum_upper A hN hk hn hq hm hM.le).1, real_window A ha hN hk hn hq hm hM⟩

/-- Integral output is possible exactly at or above the full column count. -/
theorem integral_iff {N n d M q : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hd : 1 ≤ d) (hq : 1 ≤ q) : Wireless A n d M 0 q ↔ N ≤ M :=
  ⟨below A ha hd hq (by omega), exact_wireless A⟩

/-- Even a singular table admits an exact representation at the endpoint. -/
theorem endpoint {N : ℕ} (A : Table N) (k n q : ℕ) :
    IsLeast (feasibleBits A k n q N) 0 ∧ bMin A k n q N = 0 ∧
    minBudget A k n q N = bits N := by
  have hw : 0 ∈ feasibleBits A k n q N := exact_wireless A le_rfl
  have hb : bMin A k n q N = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hw)
  refine ⟨⟨hw, fun _ _ => Nat.zero_le _⟩, hb, ?_⟩
  simp [minBudget, hb, discount, bits]

/-- The common upper bound test has the same order of precision cost. -/
theorem order_window {N k n q M : ℕ} (hN : N ≤ 2^n)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M < N) :
    (N:ℝ) / (2*M) * (q+(n:ℝ)) ≤ (bMin (orderTable N) k n q M:ℝ) ∧
    (bMin (orderTable N) k n q M:ℝ) ≤
      ((k:ℝ) + 2*(2*k+4)*(k-1)) * ((N:ℝ)/M) * (q+(n:ℝ)) :=
  real_window (orderTable N) (by rw [order_det]; exact one_ne_zero) hN hk hn hq hm hM

end Discovery.Binary
