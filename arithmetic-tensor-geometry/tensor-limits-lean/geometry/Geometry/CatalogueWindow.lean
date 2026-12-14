import Geometry.CertifiedFamily

/-! The subexponential loss, uniformly throughout the prescribed window. -/
namespace TensorLimits.Catalogue
noncomputable section
open Real

def lg (n : ℕ) := log ((n:ℝ)+2) / log 2
def Window (n q : ℕ) := 1 ≤ q ∧ (q:ℝ) ≤ n / (lg n)^2

theorem lg_ge_one (n : ℕ) : 1 ≤ lg n := by
  unfold lg
  rw [le_div_iff₀ (log_pos (by norm_num)),one_mul]
  exact log_le_log (by norm_num) (by simp)

theorem Window.le {n q : ℕ} (h : Window n q) : q ≤ n := by
  have he := lg_ge_one n
  have hp : 1 ≤ (lg n)^2 := one_le_pow₀ he
  exact_mod_cast h.2.trans (div_le_self (by positivity) hp)

theorem lg_large {B : ℝ} : ∃ n₀ : ℕ, ∀ n ≥ n₀, B ≤ lg n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (B*log 2))
  refine ⟨m,fun n hn => ?_⟩
  rw [lg,le_div_iff₀ (log_pos (by norm_num)),← exp_le_exp,exp_log (by positivity)]
  exact le_trans hm.le (le_trans (Nat.cast_le.mpr hn) (by linarith))

theorem excess {u : ℝ} (hu : 0 < u) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℕ, Window n q →
      ((n:ℝ)+2)^(3*q+2) ≤ ((2:ℝ)^n)^u := by
  obtain ⟨m,hm⟩ := lg_large (B:=5/u)
  refine ⟨m,?_⟩
  intro n hn q hq
  have hp : 0 < lg n := zero_lt_one.trans_le (lg_ge_one n)
  have hb := (div_le_iff₀ hu).mp (hm n hn)
  have hq' := (le_div_iff₀ (by positivity)).mp hq.2
  have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast hq.1
  have hh : (3*(q:ℝ)+2) * lg n ≤ u*n := by
    calc
      _ ≤ (5*(q:ℝ))*lg n := mul_le_mul_of_nonneg_right (by linarith) hp.le
      _ ≤ (lg n*u*(q:ℝ))*lg n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) hp.le
      _ = u*((q:ℝ)*(lg n)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq' hu.le
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow (by positivity),log_pow]
  unfold lg at hh
  rw [← mul_div_assoc,div_le_iff₀ (log_pos (by norm_num))] at hh
  push_cast
  simpa only [mul_assoc] using hh

theorem absorb {a u : ℝ} (hau : a < u) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℕ, Window n q →
      ((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q+2) ≤ ((2:ℝ)^n)^u := by
  obtain ⟨m,hm⟩ := excess (sub_pos.mpr hau)
  refine ⟨m,fun n hn q hq => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hm n hn q hq) (by positivity : 0 ≤ ((2:ℝ)^n)^a)).trans ?_
  rw [← Real.rpow_add (by positivity),show a + (u-a) = u by ring]

end
end TensorLimits.Catalogue
