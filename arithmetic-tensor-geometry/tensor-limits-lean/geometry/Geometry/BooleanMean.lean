import Geometry.MachineBoolean

/-! # Average prediction time in the Boolean model

A prediction with advantage η is tested at half that advantage after truncation.
The constant in the lower bound is uniform in η. The threshold on
the input length may depend on the fixed advantage.
-/

namespace TensorLimits.Machine
open TensorLimits.BooleanPrediction Filter

private lemma cubic_dominated (C : ℕ) {η : ℝ} (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (C:ℝ)*n^3 < (η/2)^2*2^n := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by positivity : 0 < (η/2)^2/(C+1)))
  filter_upwards [ht] with n hn
  change (n:ℝ)^3/2^n < (η/2)^2/(C+1) at hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  linarith only [hn,show (0:ℝ) ≤ (n:ℝ)^3 by positivity]

private lemma mean_from_padding {n C : ℕ} {E η : ℝ} (hn : 2 ≤ n)
    (hp : (C:ℝ)*n^3 < (η/2)^2*2^n)
    (he : (η/2)^2*2^n ≤ C*(n:ℝ)^2*↑(max n ⌈2*E/η⌉₊)) (hη : 0 < η) :
    η^3*2^n ≤ 16 * C * (n:ℝ)^2 * E := by
  have ht : n < ⌈2*E/η⌉₊ := by
    by_contra! h
    rw [max_eq_left h] at he
    linarith only [hp,he]
  rw [max_eq_right ht.le] at he
  have hl : (1:ℝ) < 2*E/η := by
    by_contra! h
    have hs : ⌈2*E/η⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using h)
    omega
  have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*E/η)
  have hd : (⌈2*E/η⌉₊ : ℝ)*η ≤ 4*E := by
    have h1 := (lt_div_iff₀ hη).mp hl
    have h2 := (lt_div_iff₀ hη).mp (show (⌈2*E/η⌉₊ : ℝ)-1 < 2*E/η by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ (C:ℝ)*n^2 by positivity)
  linarith only [hmul,mul_le_mul_of_nonneg_left he hη.le]

variable {I Q Γ : Type} [Fintype I] [Fintype Q] [Fintype Γ]

theorem boolean_mean (m : Machine I Q Γ) :
    ∃ D : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ {T : Address n → Bool} {E : ℝ},
      AverageForecast m E T η → (η/2)^2*2^n ≤ 56*n*leastCost T (η/2) →
        η^3*2^n ≤ D*(n:ℝ)^2*E := by
  obtain ⟨C,h⟩ := boolean_time m
  refine ⟨16*C,fun η hη hu => ?_⟩
  filter_upwards [cubic_dominated C hη,eventually_ge_atTop 2] with n hp hn
  intro T E he hl
  have ht := h hn (le_max_left _ _) (average_forecast he (by omega) hη)
    (by positivity) (by linarith) hl
  push_cast
  exact mean_from_padding hn hp ht hη

end TensorLimits.Machine
