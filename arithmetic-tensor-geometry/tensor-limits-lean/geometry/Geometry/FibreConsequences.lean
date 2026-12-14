import Geometry.FibreTheorem
import Geometry.BooleanMean

/-! # Time bounds and common hard tables -/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Prediction (lg_mono lg_two)
open TensorLimits.Entropy TensorLimits.Machine Filter Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

lemma SharpBoolean.bound {T : Input n → Bool} (ht : SharpBoolean T)
    (hn : 2 ≤ n) (η : ℝ) (hp : 0 < η) (he : η ≤ 1/2) :
    η^2*2^n ≤ 56*n*leastCost T η := by
  have h := (ht η hp he).1
  let m := η^2 * 2^n
  have hm : 0 ≤ m := by unfold m; positivity
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ lg (n+m) := lg_two.symm.le.trans
    (lg_mono (by norm_num) (hn'.trans (le_add_of_nonneg_right hm)))
  have hk : (n:ℝ)+m ≤ 2^(n+1) := by
    have h1 : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    have h2 := mul_le_mul_of_nonneg_right (show η^2 ≤ 1 by nlinarith)
      (show (0:ℝ) ≤ 2^n by positivity)
    unfold m
    rw [pow_succ (2:ℝ) n]
    linarith
  have hu : lg (n+m) ≤ 2*n := by
    apply le_trans (lg_mono (by linarith) hk)
    rw [Prediction.lg_dyadic]
    push_cast
    linarith
  have ha : m / lg (n+m) ≤ 28*leastCost T η := (le_max_right _ _).trans h
  exact ((div_le_iff₀ (by linarith : 0 < lg (n+m))).mp ha).trans
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (by ring_nf; exact le_rfl))

variable {I Q Γ : Type} [Fintype I] [Fintype Q] [Fintype Γ]

theorem sharp_time (m : Machine I Q Γ) :
    ∃ C : ℕ, ∀ {n t : ℕ} {T : Input n → Bool} {η : ℝ}, 2 ≤ n → n ≤ t →
      SharpBoolean T → Forecast m t T η → 0 < η → η ≤ 1/2 →
        η^2*2^n ≤ C*(n:ℝ)^2*t := by
  obtain ⟨C,h⟩ := boolean_time m
  refine ⟨C,?_⟩
  intro n t T η hn ht hs hf hp he
  exact h hn ht hf hp he (hs.bound hn η hp he)

theorem sharp_mean (m : Machine I Q Γ) :
    ∃ C : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ᶠ n : ℕ in atTop,
      ∀ {T : Input n → Bool} {E : ℝ}, SharpBoolean T → AverageForecast m E T η →
        η^3*2^n ≤ C*(n:ℝ)^2*E := by
  obtain ⟨C,h⟩ := boolean_mean m
  refine ⟨C,fun η hp he => ?_⟩
  filter_upwards [h η hp he,eventually_ge_atTop 2] with n h' hn
  intro T E hs hf
  exact h' hf (hs.bound hn _ (by positivity) (by linarith))

theorem common_sharp (n : ℕ) (hn : 128 ≤ n.log2) :
    ∃ B : Finset (Input n → Bool), B.card*(n.log2+1) ≤ 4*2^(2^n) ∧
      ∀ T ∉ B, SharpBoolean T ∧ CommonTables.Hard T := by
  have hr := fibre_rate n hn
  rw [Nat.add_mul] at hr
  obtain ⟨A,hA,hT⟩ := theorem_8_4_random n hn
  obtain ⟨B,hB,hU⟩ := CommonTables.almost_all n (by omega)
  refine ⟨A ∪ B,?_,?_⟩
  · have hb := (Nat.mul_le_mul_left B.card (show n.log2+1 ≤ n+1 by omega)).trans hB
    apply le_trans (Nat.mul_le_mul_right _ (card_union_le _ _))
    rw [Nat.add_mul]
    omega
  · intro T ht
    simp only [mem_union,not_or] at ht
    exact ⟨hT T ht.1,hU T ht.2⟩

theorem common_sharp_exists (n : ℕ) (hn : 128 ≤ n.log2) :
    ∃ T : Input n → Bool, SharpBoolean T ∧ CommonTables.Hard T := by
  obtain ⟨B,hB,h⟩ := common_sharp n hn
  have hs : B.card < (univ : Finset (Input n → Bool)).card := by
    simp only [card_univ,Fintype.card_fun,Input,Fintype.card_fin,Fintype.card_bool]
    by_contra! h'
    have hh := Nat.mul_le_mul h' (show 5 ≤ n.log2+1 by omega)
    have : 0 < 2^(2^n) := by positivity
    omega
  obtain ⟨T,_,ht⟩ := exists_mem_notMem_of_card_lt_card hs
  exact ⟨T,h T ht⟩

end
end TensorLimits.BooleanPrediction
