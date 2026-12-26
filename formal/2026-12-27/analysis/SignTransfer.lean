import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The finite-height tail constant and the sign implications in the
Voros criterion. The analytic estimates and certified initial segment
are external inputs. Formal development assisted by Astra (OpenAI Codex). -/
noncomputable section
namespace SignTransfer
open Real Filter Asymptotics Topology

def height : ℝ := 3*10^12
def tailCost : ℝ := (1/2) * Real.exp (3/height) *
  (1+4*10^60 / height^2) ^ (1/4 : ℝ) * (4*(Real.log height + 1) / height)

theorem tail_bound : tailCost < 17/1000 := by
  have hl : Real.log height < 29 := by
    rw [Real.log_lt_iff_lt_exp (by unfold height; positivity)]
    have h := pow_lt_pow_left₀ (show (2.71:ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (by norm_num) (show (29:ℕ) ≠ 0 by decide)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact lt_trans (by unfold height; norm_num) h
  have he : Real.exp (3/height) ≤ 1001/1000 := by
    unfold height
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)
  have hr : (1+4*10^60 / height^2) ^ (1/4 : ℝ) ≤ 820000000 := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (by norm_num) (show (4:ℕ) ≠ 0 by decide)
    rw [← Real.rpow_mul_natCast (by unfold height; positivity)] at h'
    norm_num [height] at h'
  have hh : 0 < height := by unfold height; positivity
  have hpos : 0 ≤ Real.log height := Real.log_nonneg (by unfold height; norm_num)
  unfold tailCost
  calc
    _ ≤ (1/2:ℝ) * (1001/1000) * 820000000 * (4*(29+1)/height) := by
      gcongr
    _ < _ := by norm_num [height]

theorem finite_transfer {x main vertical slit extra : ℝ} (hx : x = main + vertical + slit + extra)
    (hm : 3.29 ≤ main) (hv : |vertical| ≤ 0.912) (hs : |slit| ≤ 0.051)
    (ht : |extra| ≤ tailCost) : 2.30 < x := by
  linarith [(abs_le.mp hv).1,(abs_le.mp hs).1,(abs_le.mp ht).1,tail_bound]

theorem positive {L : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → n ≤ 512 → 0 < L n)
    (h : ∀ n, 512 ≤ n → ∃ m v s : ℝ, L n = m+v+s ∧ 3 ≤ m ∧ |v| ≤ 1.1 ∧ |s| ≤ 0.051) :
    ∀ n, 1 ≤ n → 0 < L n := by
  intro n hn
  rcases le_total n 512 with hs|hs
  · exact hc n hn hs
  obtain ⟨m,v,s,he,hm,hv,hsl⟩ := h n hs
  linarith [(abs_le.mp hv).1,(abs_le.mp hsl).1]

theorem finite_range {L : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → n ≤ 512 → 0 < L n)
    (h : ∀ n, 512 ≤ n → n ≤ 10^30 → ∃ m v s t : ℝ,
      L n = m+v+s+t ∧ 3.29 ≤ m ∧ |v| ≤ 0.912 ∧ |s| ≤ 0.051 ∧ |t| ≤ tailCost) :
    ∀ n, 1 ≤ n → n ≤ 10^30 → 0 < L n := by
  intro n hn hu
  rcases le_total n 512 with hs|hs
  · exact hc n hn hs
  obtain ⟨m,v,s,t,he,hm,hv,hsl,ht⟩ := h n hs hu
  exact lt_trans (by norm_num) (finite_transfer he hm hv hsl ht)
#print axioms tail_bound
#print axioms finite_transfer
#print axioms positive
#print axioms finite_range
end SignTransfer
end
