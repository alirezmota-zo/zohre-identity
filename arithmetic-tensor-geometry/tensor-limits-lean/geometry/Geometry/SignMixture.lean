import Geometry.Tails

/-! # Second moments of a mixture over orthogonal signs -/
namespace TensorLimits.Tails
noncomputable section
open Real Finset
open scoped Classical

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]

def tilt (a : ℝ) (p T : α → Bool) := ∏ x, (1 + a * (if T x = p x then (1:ℝ) else -1))

def mixture (a : ℝ) (p : ι → α → Bool) (T : α → Bool) := ∑ i, tilt a (p i) T

lemma tilt_sum (a : ℝ) (p : α → Bool) :
    ∑ T : α → Bool, tilt a p T = (2:ℝ)^Fintype.card α := by
  unfold tilt
  rw [← Fintype.prod_sum (κ := fun _ : α => Bool)
    (fun i b => 1+a*(if b = p i then 1 else -1))]
  have he (i : α) : (∑ b : Bool, (1+a*(if b = p i then 1 else -1))) = 2 := by
    rw [Fintype.sum_bool]
    cases p i <;> simp <;> ring
  simp only [he, prod_const, card_univ]

lemma tilt_mixed (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (p q : α → Bool) :
    (∑ T : α → Bool, tilt a p T * tilt a q T) ≤
      2^Fintype.card α * Real.exp (a^2 * score p q) := by
  unfold tilt
  simp only [←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : α => Bool)
    (fun i b => (1+a*(if b = p i then 1 else -1))*(1+a*(if b = q i then 1 else -1)))]
  have h (i : α) : (∑ b : Bool,
      (1+a*(if b = p i then 1 else -1))*(1+a*(if b = q i then 1 else -1))) =
      2 * (a^2*(if q i = p i then 1 else -1) + 1) := by
    rw [Fintype.sum_bool]
    cases p i <;> cases q i <;> simp <;> ring
  simp only [h,Finset.prod_mul_distrib,prod_const,card_univ,score,Finset.mul_sum,Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod
  · intro i _
    split <;> nlinarith
  · intro i _
    exact Real.add_one_le_exp _

lemma tilt_covariance (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (p q : α → Bool) :
    (∑ T : α → Bool, (tilt a p T - 1)*(tilt a q T - 1)) ≤
      2^Fintype.card α * (Real.exp (a^2 * score p q)-1) := by
  simp only [sub_mul,mul_sub,mul_one,one_mul,sum_sub_distrib,tilt_sum,
    Finset.sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  linarith [tilt_mixed a ha hb p q]

theorem mixture_variance (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (p : ι → α → Bool)
    (hp : ∀ i j, i ≠ j → score (p i) (p j) = 0) :
    (∑ T : α → Bool, (mixture a p T - Fintype.card ι)^2) ≤
      2^Fintype.card α * (Fintype.card ι : ℝ) * Real.exp (a^2*Fintype.card α) := by
  have he (T : α → Bool) :
      mixture a p T - Fintype.card ι = ∑ i, (tilt a (p i) T - 1) := by
    simp [mixture,sum_sub_distrib]
  simp only [he,sq (∑ i, (tilt a (p i) _ - 1)),Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  let D := 2^Fintype.card α * Real.exp (a^2*Fintype.card α)
  calc
    _ ≤ ∑ _i : ι, D := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ j : ι, if i = j then D else 0 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          refine le_trans (tilt_covariance a ha hb (p j) (p i)) ?_
          by_cases hij : i = j
          · subst j
            have hs : score (p i) (p i) = Fintype.card α := by simp [score]
            rw [hs,if_pos rfl]
            exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
          · simp [hp j i (Ne.symm hij),hij]
        _ = D := by simp
    _ = _ := by rw [Finset.sum_const,card_univ,nsmul_eq_mul]; unfold D; ring

end
end TensorLimits.Tails
