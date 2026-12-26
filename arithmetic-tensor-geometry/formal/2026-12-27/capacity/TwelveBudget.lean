import TwelveProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Twelve
open Real

noncomputable def scale (w : ℤ) (K : ℝ) :=
  max (log w / log 2) (log K / log 2)

noncomputable def bits (w : ℤ) (K : ℝ) : ℕ :=
  ⌈log (48 * (w:ℝ) * K) / log 2⌉₊

theorem bits_spec {w : ℤ} {K : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) :
    48 * (w:ℝ) * K ≤ 2 ^ bits w K ∧ (bits w K:ℝ) ≤ 3 * scale w K := by
  have hw' : (2:ℝ) ≤ w := by exact_mod_cast hw
  have hp : 0 < K := by linarith
  have h₁ : 0 < (w:ℝ) := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hpos : 1 ≤ 48 * (w:ℝ) * K := by nlinarith
  have hlog := log_nonneg hpos
  unfold bits scale
  constructor
  · apply (log_le_log_iff (by linarith) (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  · apply (Nat.ceil_lt_add_one (div_nonneg hlog h₂.le)).le.trans
    let H := max (log w / log 2) (log K / log 2)
    have h₃ : log w ≤ H * log 2 := (div_le_iff₀ h₂).mp (le_max_left _ _)
    have h₄ : log K ≤ H * log 2 := (div_le_iff₀ h₂).mp (le_max_right _ _)
    have h₅ : log 48 ≤ 6 * log 2 := by
      have hh := log_le_log (show (0:ℝ)<48 by norm_num) (show (48:ℝ)≤2^6 by norm_num)
      rw [log_pow] at hh
      norm_num at hh
      exact hh
    have h₆ : 8 * log 2 ≤ log K := by
      have hh := log_le_log (show (0:ℝ)<2^8 by norm_num)
        (show (2:ℝ)^8 ≤ K by norm_num; exact hK)
      rw [log_pow] at hh
      norm_num at hh
      exact hh
    rw [log_mul (by positivity) hp.ne', log_mul (by norm_num) h₁.ne']
    change _ ≤ 3 * H
    rw [← le_sub_iff_add_le, div_le_iff₀ h₂]
    linarith

/-- A single budget valid for every binary tensor or integer-valued array,
conditional on a covering family at the stated range. -/
theorem budget_from_addresses {I S Z : Type} [Fintype I] [Fintype S] [Nonempty S]
    [Fintype Z] [DecidableEq Z] {x : I → S → Z} {w : ℤ} {K : ℝ}
    (hw : 2 ≤ w) (hK : 256 ≤ K) {R k P : ℕ} (hk : 0 < k) (hr : k*R ≤ 2048*P)
    (d : Fin 12 → Address x R (bits w K)) (cover : ∀ i, ∃ l, (d l).hits i) :
    ∃ b : ℕ, (b:ℝ) ≤ 12288 * scale w K * P / k ∧
      ∀ T : I → ℤ, Reads x w K b T := by
  obtain ⟨hl,hu⟩ := bits_spec hw hK
  exact ⟨2*R*bits w K, precision hk hr hu,
    from_addresses d cover w (by omega) (by linarith) hl⟩

#print axioms bits_spec
#print axioms budget_from_addresses
end Twelve
