import Zohre.Products
import Zohre.Tails

/-! Absolute convergence of the generalised products, including the
full-zero companion, by comparison with the estimates for Theorem 1. -/
open Complex
noncomputable section
namespace Zohre

lemma primeTerm_two (p : Nat.Primes) : primeTerm 2 p = primeFactor p := by
  simp [primeTerm,primeFactor,Finset.sum_range_succ]
  ring_nf

theorem primes_absolute (n : ℕ) (hn : 2 ≤ n) :
    Summable (fun p => ‖primeTerm n p - 1‖) := by
  refine absolute_convergence.1.of_nonneg_of_le (fun p => norm_nonneg _) ?_
  intro p
  have hd : ∑ k ∈ Finset.range (2+1), (p:ℝ)^k ≤ ∑ k ∈ Finset.range (n+1), (p:ℝ)^k := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => by positivity)
  have h0 : 0 < ∑ k ∈ Finset.range (2+1), (p:ℝ)^k := by
    simp [Finset.sum_range_succ]
    positivity
  have hl : pf p ≤ primeTerm n p := by
    have h1 : pf p ≤ primeFactor p := by
      rw [pf,pow_two]
      exact mul_le_of_le_one_right (p_bounds p).1.le (p_bounds p).2
    apply h1.trans
    rw [← primeTerm_two,primeTerm,primeTerm]
    exact sub_le_sub_left (one_div_le_one_div_of_le h0 hd) _
  have hu : primeTerm n p ≤ 1 := sub_le_self _ (by positivity)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm,abs_sub_comm (pf p),
    abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg (sub_nonneg.mpr (pf_bounds p).2)]
  exact sub_le_sub_left hl _

lemma lower_den (b : ℕ) (hb : 2 ≤ b) (i : Upper) :
    (rho i).im^2+3 ≤ ‖4 * rotate (rho i) ^ 2 + q b‖ := by
  have hh : 4*(rotate (rho i)).im^2 < 1 := inStrip zeros i
  have hg : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  apply le_trans _ (Complex.re_le_norm _)
  change (rotate (rho i)).re^2 + 3 ≤ _
  norm_num [q,pow_two,mul_re,mul_im]
  nlinarith [sq_nonneg (rotate (rho i)).re]

theorem zeros_absolute (a b : ℕ) (hb : 2 ≤ b) :
    Summable (fun i => ‖zeroTerm a b i - 1‖) := by
  have hm : Summable (fun i : Upper => (2:ℝ) / ((rho i).im^2 + 3)) :=
    summable_of_sum_le (fun _ => by positivity) log_moment
  refine (hm.mul_left (‖q b - q a‖^2)).of_nonneg_of_le (fun i => norm_nonneg _) ?_
  intro i
  let d := 4 * rotate (rho i) ^ 2 + q b
  have hd : (rho i).im^2+3 ≤ ‖d‖ := lower_den b hb i
  have hd' : 0 < ‖d‖ := lt_of_lt_of_le (by positivity) hd
  have he : 1 / ‖d‖ ^ 2 ≤ 2 / ((rho i).im^2 + 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (‖d‖-1)]
  have h := abs_norm_sub_norm_le (1 - (q b-q a)^2/d^2) (1:ℂ)
  rw [norm_one,sub_right_comm,sub_self,zero_sub,norm_neg,norm_div,norm_pow,norm_pow] at h
  rw [Real.norm_eq_abs]
  apply h.trans
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he (sq_nonneg ‖q b - q a‖)

theorem companion_absolute :
    Summable (fun i : Upper => ‖‖1 - 36 / (6 + rho i * (1-rho i))^2‖ - 1‖) := by
  have e (i : Upper) : ‖1 - 36 / (6 + rho i * (1-rho i))^2‖ = zeroTerm 0 3 i := by
    rw [← originalFactor]
    norm_num [zeroTerm,full,q]
  simp_rw [e]
  exact zeros_absolute 0 3 (by decide)

end Zohre
