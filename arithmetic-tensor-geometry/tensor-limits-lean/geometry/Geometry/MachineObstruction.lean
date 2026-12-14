import Geometry.MachineSimulation
import Geometry.MachineExpected

/-! # Proposition 8.1 and its time consequences

All constants are chosen before the truth table, agreement threshold,
input length, prediction time and readout parameters.
-/

namespace TensorLimits.Machine
open Filter
variable {I Q Γ : Type} [Fintype I] [Fintype Q] [Fintype Γ]

theorem machine_predicts (m : Machine I Q Γ) : ∃ D, Predicts m D := by
  obtain ⟨C,h⟩ := simulation m
  exact ⟨_,prediction_of_simulation m C h⟩

theorem proposition_8_1 (m : Machine I Q Γ) :
    ∃ D : ℕ, ∀ {n t : ℕ} {T : Address n → Bool} {η : ℝ}, 2 ≤ n → n ≤ t → Forecast m t T η →
      ∀ (b : ℕ) (w : ℤ) (K : ℝ), 0 ≤ K →
        Feasible T b η w K (ST T b η w K) ∧ ST T b η w K ≤ D*t*t.log2 := by
  obtain ⟨C,h⟩ := machine_predicts m
  refine ⟨2*C,?_⟩
  intro n t T η hn ht hp b w K hk
  have hl : 1 ≤ t.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  obtain ⟨hf,hb⟩ := h hn ht hp b w K hk
  exact ⟨hf,hb.trans ((Nat.mul_le_mul_left (C*t) (by omega : t.log2+1 ≤ 2*t.log2)).trans_eq
    (by ring))⟩

theorem worst_time (m : Machine I Q Γ) (A : ℕ) :
    ∃ C : ℕ, ∀ {n t : ℕ} {T : Address n → Bool} {η : ℝ} {b : ℕ} {w : ℤ} {K : ℝ},
      2 ≤ n → n ≤ t → Forecast m t T η → 0 ≤ K → 2^(n/2) ≤ A * ST T b η w K →
        2^(n/2) ≤ C*n*t := by
  obtain ⟨D,h⟩ := machine_predicts m
  refine ⟨2*A*D+1,?_⟩
  intro n t T η b w K hn ht hp hk hl
  exact prediction_time h hn ht hp hk hl

theorem superpolynomial (m : Machine I Q Γ) (d B A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {t : ℕ} {T : Address n → Bool} {η : ℝ} {b : ℕ} {w : ℤ} {K : ℝ},
      n ≤ t → Forecast m t T η → 0 ≤ K → 2^(n/2) ≤ A * ST T b η w K → B*n^d < t := by
  obtain ⟨D,h⟩ := machine_predicts m
  exact no_polynomial h d B A


/-- At large n the lower bound forces the truncation length above n. -/
lemma removes_padding {n C : ℕ} {E η : ℝ} (hn : 2 ≤ n) (hp : C*n^2 < 2^(n/2))
    (he : 2^(n/2) ≤ C*n*max n ⌈2*E/η⌉₊) (hη : 0 < η) :
    η * 2^(n/2) ≤ 4 * C * n * E := by
  have ht : n < ⌈2*E/η⌉₊ := by
    by_contra! h
    rw [max_eq_left h, Nat.mul_assoc, ← sq] at he
    exact hp.not_ge he
  rw [max_eq_right ht.le] at he
  have hx : (2:ℝ)^(n/2) ≤ (C:ℝ)*n*⌈2*E/η⌉₊ := by exact_mod_cast he
  have hl : (1:ℝ) < 2*E/η := by
    by_contra! h
    have hs : ⌈2*E/η⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using h)
    omega
  have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*E/η)
  have hd : (⌈2*E/η⌉₊ : ℝ)*η ≤ 4*E := by
    have h1 := (lt_div_iff₀ hη).mp hl
    have h2 := (lt_div_iff₀ hη).mp (show (⌈2*E/η⌉₊ : ℝ)-1 < 2*E/η by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ (C:ℝ)*n by positivity)
  linarith only [hmul,mul_le_mul_of_nonneg_left hx hη.le]

theorem expected_time (m : Machine I Q Γ) (A : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {T : Address n → Bool} {η E : ℝ} {b : ℕ} {w : ℤ} {K : ℝ},
      0 < η → AverageForecast m E T η → 0 ≤ K → 2^(n/2) ≤ A * ST T b (η/2) w K →
        η * 2^(n/2) ≤ 4 * C * n * E := by
  obtain ⟨C,h⟩ := worst_time m A
  refine ⟨C,?_⟩
  filter_upwards [power_dominates 2 C,eventually_ge_atTop 2] with n hp hn
  intro T η E b w K hη he hk hl
  exact removes_padding hn hp (h hn (le_max_left _ _) (average_forecast he (by omega) hη) hk hl) hη

end TensorLimits.Machine
