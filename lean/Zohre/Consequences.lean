import Zohre.Absolute
import Zohre.Corollary
import Zohre.Tails
import Zohre.Combine

/-! The two factors in the displayed identity and the quantitative
bound for their finite approximations. -/
open Complex
open scoped ComplexOrder
noncomputable section
namespace Zohre
open Laurent Families

lemma pr_two : pr 2 = P := by
  unfold pr P
  exact congrArg (fun f : Nat.Primes → ℝ => ∏' p, f p) (funext primeTerm_two)

theorem individual_factors (hx : AlgebraicIndependent K x)
    (hid : zohreProduct rho = 8 / 15) :
    Transcendental K ((P : ℂ)^2) ∧
    Transcendental K ((∏' i : Upper, hf i : ℝ) : ℂ) := by
  have hp := (p_grade 2 (by decide)).pow 2
  rw [pr_two] at hp
  have hpw : (2:ℤ) * pg 2 wt = 2 := by rw [pg_wt (by decide)]; decide
  refine ⟨transcendental_grade hx hp (by push_cast; rw [hpw]; decide), ?_⟩
  have eq : ((∏' i : Upper, hf i : ℝ) : ℂ) = ((8/15:ℚ):ℂ) / (P:ℂ)^2 := by
    rw [eq_div_iff hp.ne,mul_comm]
    rw [product_eq] at hid
    change P^2 * ∏' i, hf i = 8 / 15 at hid
    simpa using congrArg (fun t : ℝ => (t:ℂ)) hid
  rw [eq]
  refine transcendental_grade hx ((Grade.rat (8/15) (by norm_num)).div hp) ?_
  norm_num [pg_wt (show 2 ≤ (2:ℕ) by decide),pw]

theorem finite_bound_of_identity (hid : zohreProduct rho = 8 / 15)
    (N : ℕ) (T : ℝ) (hn : 0 < N) (ht : 0 < T) :
    0 ≤ truncated N T - 8 / 15 ∧
    truncated N T - 8 / 15 ≤ 2/(N:ℝ) + 18/T^2 * Real.log (Real.pi/3) := by
  simpa only [hid] using truncation N T hn ht

end Zohre
