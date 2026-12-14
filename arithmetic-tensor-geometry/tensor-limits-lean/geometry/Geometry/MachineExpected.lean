import Geometry.MachinePrediction

/-! # Truncation for finite random sources

Average running time is taken jointly over random tapes and uniform inputs.
The output must persist from the stopping time onward. The calculation
charges every lost correct answer to at least t units of running time. -/
noncomputable section
namespace TensorLimits.Machine
open Finset
open scoped Classical
variable {I Q Γ : Type} {n t : ℕ} {η E : ℝ}

def AverageForecast (m : Machine I Q Γ) (E : ℝ) (T : Address n → Bool) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (c : Ω → Address n → Config I Q Γ)
    (τ : Ω → Address n → ℕ), (∀ r, Initial (c r)) ∧
      (∀ r x t, τ r x ≤ t → (signal m t (c r x) ↔ signal m (τ r x) (c r x))) ∧
      (∑ r, ∑ x, (τ r x : ℝ)) ≤ Fintype.card Ω * (E * 2^n) ∧
      Fintype.card Ω * ((1/2+η)*2^n) ≤
        ∑ r, ((correctSet T (fun x => signal m (τ r x) (c r x))).card : ℝ)

private lemma charge_delay (T : Address n → Bool) (p q : Address n → Prop)
    (τ : Address n → ℕ) (h : ∀ x, τ x ≤ t → (q x ↔ p x)) :
    (t:ℝ) * (correctSet T p).card ≤
      t * ((correctSet T q).card : ℝ) + ∑ x, (τ x : ℝ) := by
  have he (f : Address n → Prop) :
      ((correctSet T f).card : ℝ) = ∑ x, if (f x ↔ T x = true) then 1 else 0 :=
    (sum_boole _ _).symm
  rw [he,he,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : τ x ≤ t
  · simp [h x hx]
  · have ht : (t : ℝ) ≤ τ x := by exact_mod_cast le_of_not_ge hx
    split_ifs <;> simp <;> linarith

theorem truncated_forecast {m : Machine I Q Γ} {T : Address n → Bool}
    (h : AverageForecast m E T η) (ht : 0 < t) (hb : 2*E ≤ t*η) :
    Forecast m t T (η/2) := by
  obtain ⟨Ω,hΩ,hne,c,τ,hc,hs,he,ha⟩ := h
  refine ⟨Ω,hΩ,hne,c,hc,?_⟩
  have hcharge := sum_le_sum (s:=univ) (fun r _ =>
    charge_delay T _ _ (τ r) (fun x => hs r x t))
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hcharge
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h₁ := (mul_le_mul_of_nonneg_left ha ht'.le).trans
    (hcharge.trans (add_le_add_right he _))
  have h₂ := mul_le_mul_of_nonneg_left hb
    (show (0:ℝ) ≤ Fintype.card Ω * (2:ℝ)^n by positivity)
  apply (mul_le_mul_iff_right₀ ht').mp
  linarith only [h₁,h₂]

theorem average_forecast {m : Machine I Q Γ} {T : Address n → Bool}
    (h : AverageForecast m E T η) (hn : 1 ≤ n) (hη : 0 < η) :
    Forecast m (max n ⌈2*E/η⌉₊) T (η/2) := by
  refine truncated_forecast h (lt_of_lt_of_le hn (le_max_left _ _)) ?_
  exact (div_le_iff₀ hη).mp (Nat.ceil_le.mp (le_max_right _ _))

end TensorLimits.Machine
