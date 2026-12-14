import Upper.Construction
import Upper.Budget
import Review.Converse

/-!
# Theorem 5.1: the uniform precision window

The hypotheses and the model are those of the addendum. For arity k,
the argument of Wireless is d = k − 1. Equations (5.1) and (5.2) are
proved directly via the Chinese remainder theorem. No axiom about curves
or about the availability of multiplication-friendly embeddings is used.
-/
namespace Discovery.Upper
open Alphabet Rate

/-- The set over which the precision is minimized. -/
def feasibleBits (k n q M : ℕ) : Set ℕ :=
  {b | Wireless n (k-1) M b q}

/-- We prove that this infimum belongs to the feasible set. -/
noncomputable def bMin (k n q M : ℕ) : ℕ := sInf (feasibleBits k n q M)

noncomputable def minBudget (k n q M : ℕ) : ℝ :=
  bits M + discount (bMin k n q M) q

/-- Feasibility, minimality, and the upper bound with the smaller constant.
Only the Chinese remainder construction is used for this implication. -/
theorem minimum_upper {k n q M : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M ≤ 2^n) :
    IsLeast (feasibleBits k n q M) (bMin k n q M) ∧
    bMin k n q M * M ≤ safeConstant (k-1) * 2^n * (q+n) := by
  obtain ⟨hw, hc⟩ := construction hn (by omega : 1 ≤ k-1) hq hm hM
  have hp : precision n (k-1) q M ∈ feasibleBits k n q M := hw
  have he : (feasibleBits k n q M).Nonempty := ⟨_, hp⟩
  exact ⟨⟨Nat.sInf_mem he, fun _ h => Nat.sInf_le h⟩,
    le_trans (Nat.mul_le_mul_right M (Nat.sInf_le hp)) hc⟩

/-- The upper inequality of (5.1) at the explicit constant from the paper.
We state it over naturals, with the positive denominator M cleared. -/
theorem geometric_upper_bound {k n q M : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M < 2^n) :
    Wireless n (k-1) M (bMin k n q M) q ∧
    bMin k n q M * M ≤ paperConstant (k-1) * 2^n * (q+n) := by
  obtain ⟨hl,hb⟩ := minimum_upper hk hn hq hm hM.le
  exact ⟨hl.1, hb.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (safe_le_paper _)))⟩

/-- Both sides of (5.1), and an explicit uniform error interval for (5.2).
All four parameters are quantified. The only hypotheses are size conditions. -/
theorem theorem_5_1 {k n q M : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M < 2^n) :
    IsLeast (feasibleBits k n q M) (bMin k n q M) ∧
    2^n * (q+n) ≤ 2 * (bMin k n q M * M) ∧
    bMin k n q M * M ≤ safeConstant (k-1) * 2^n * (q+n) ∧
    (n:ℝ) + bits (1+(n:ℝ)/q) - 1 ≤ minBudget k n q M ∧
    minBudget k n q M ≤ (n:ℝ) + bits (1+(n:ℝ)/q) +
      bits ((safeConstant (k-1):ℝ)+1) := by
  obtain ⟨hl, hb⟩ := minimum_upper hk hn hq hm hM.le
  have hw : Wireless n (k-1) M (bMin k n q M) q := hl.1
  have lo := Review.uniform_lower (by omega : 1 ≤ k-1) hq hM hw
  exact ⟨hl,lo,hb,budget_window hq hm hM.le lo hb⟩

/-- Real-valued version in the notation of equation (5.1). -/
theorem real_window {k n q M : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M < 2^n) :
    (2:ℝ)^n / (2*M) * (q+(n:ℝ)) ≤ (bMin k n q M:ℝ) ∧
    (bMin k n q M:ℝ) ≤ (paperConstant (k-1):ℝ) * ((2:ℝ)^n/M) * (q+(n:ℝ)) := by
  have lo := (theorem_5_1 hk hn hq hm hM).2.1
  have hi := (geometric_upper_bound hk hn hq hm hM).2
  have hl : (2:ℝ)^n * (q+(n:ℝ)) ≤ 2 * ((bMin k n q M:ℝ)*M) := by
    exact_mod_cast lo
  have hu : (bMin k n q M:ℝ)*M ≤ (paperConstant (k-1):ℝ) * 2^n * (q+(n:ℝ)) := by
    exact_mod_cast hi
  have hpos : 0 < (M:ℝ) := by positivity
  constructor
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hu]

/-- The endpoint has no denominator cost. -/
theorem endpoint (k n q : ℕ) :
    IsLeast (feasibleBits k n q (2^n)) 0 ∧ bMin k n q (2^n) = 0 ∧
    minBudget k n q (2^n) = n := by
  have hw : 0 ∈ feasibleBits k n q (2^n) := Integral.exact_wireless le_rfl
  have hb : bMin k n q (2^n) = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hw)
  refine ⟨⟨hw, fun _ _ => Nat.zero_le _⟩, hb, ?_⟩
  unfold minBudget
  rw [hb, Nat.cast_pow, Nat.cast_ofNat, bits_two_pow]
  simp [discount,bits]

end Discovery.Upper
