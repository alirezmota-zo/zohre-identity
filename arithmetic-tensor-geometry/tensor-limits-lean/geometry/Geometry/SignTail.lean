import Geometry.SignMixture

/-! # Large correlations with an orthogonal family of signs -/
namespace TensorLimits.Tails
noncomputable section
open Real Finset
open scoped Classical

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]

private lemma factor_tilt {y : ℝ} (hl : -1 ≤ y) (hu : y ≤ 1) :
    1 + y ≤ Real.exp (y-y^2/8) := by
  have hsq : y^2 ≤ 1 := by nlinarith
  have hy : (7/8:ℝ)^2 ≤ (1-y/8)^2 := by nlinarith
  calc
    _ ≤ ((y-y^2/8)/2 + 1)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg y)]
    _ ≤ (Real.exp ((y-y^2/8)/2))^2 :=
      pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _
    _ = _ := by rw [sq,←Real.exp_add]; congr 1; ring

omit [DecidableEq α] in
lemma tilt_score (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (p T : α → Bool) :
    tilt a p T ≤ Real.exp (a * score p T - a^2/8 * Fintype.card α) := by
  have he : a^2/8 * Fintype.card α = ∑ _ : α, a^2/8 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rw [score,Finset.mul_sum,he,←sum_sub_distrib,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    split <;> linarith
  · intro i _
    split
    · simpa using factor_tilt (y:=a) (by linarith) hb
    · simpa using factor_tilt (y:=-a) (by linarith) (by linarith)

private lemma exp_le_four_pow (k : ℕ) : Real.exp k ≤ (4:ℝ)^k := by
  rw [←mul_one (k:ℝ),Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le _ _
  have h := (abs_le.mp (Real.exp_bound (n:=4) (x:=1) (by simp) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem sign_tail (p : ι → α → Bool) (hp : ∀ i j, i ≠ j → score (p i) (p j) = 0)
    (k : ℕ) (hk : 16 ≤ k) (hf : k ≤ Fintype.card α) :
    ((Finset.univ.filter (fun T : α → Bool =>
      ¬ ∃ i, Real.sqrt (k*(Fintype.card α:ℝ)) ≤ 16 * score (p i) T)).card : ℝ) *
      Fintype.card ι ≤ 2^Fintype.card α * 4 * 4^k := by
  let D := (Fintype.card α:ℝ)
  let J := (Fintype.card ι:ℝ)
  have hD : 0 < D := by unfold D; exact_mod_cast (show 0 < Fintype.card α by omega)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
  let a := Real.sqrt (k / D)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have haD : a^2 * D = k := by
    rw [show a^2 = k/D from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hD.ne']
  have hb : a ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ hD
    rw [haD,one_pow,one_mul]
    unfold D
    exact_mod_cast hf
  have hs : a * Real.sqrt (k*D) = k := by
    have h : (a * Real.sqrt (k*D))^2 = (k:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (show 0 ≤ (k:ℝ)*D by positivity),←mul_assoc,mul_comm (a^2) _,mul_assoc,haD,sq]
    exact le_antisymm (le_of_sq_le_sq h.le (by positivity)) (le_of_sq_le_sq h.ge (by positivity))
  let bad := Finset.univ.filter (fun T : α → Bool => ¬ ∃ i,
    Real.sqrt (k*D) ≤ 16 * score (p i) T)
  have hsmall (T : α → Bool) (hT : T ∈ bad) (i : ι) : tilt a (p i) T ≤ 1/2 := by
    have hlow : 16 * score (p i) T < Real.sqrt (k*D) :=
      lt_of_not_ge (fun hi => (mem_filter.mp hT).2 ⟨i,hi⟩)
    apply (tilt_score a ha hb (p i) T).trans
    apply le_trans (b:=Real.exp (-1))
    · apply Real.exp_le_exp.mpr
      change a * score (p i) T - a^2/8 * D ≤ -1
      nlinarith [mul_le_mul_of_nonneg_left hlow.le ha]
    · rw [Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hmix (T : α → Bool) (hT : T ∈ bad) : J^2/4 ≤ (mixture a p T - J)^2 := by
    have he : mixture a p T ≤ ∑ _ : ι, (1:ℝ)/2 := sum_le_sum (fun i _ => hsmall T hT i)
    rw [sum_const,card_univ,nsmul_eq_mul] at he
    change mixture a p T ≤ J * (1/2) at he
    nlinarith
  by_cases hpos : 0 < J
  · have hvar := mixture_variance a ha hb p hp
    rw [haD] at hvar
    have hcheb : (bad.card:ℝ)*(J^2/4) ≤ 2^Fintype.card α * J * 4^k := by
      calc
        _ = ∑ _ ∈ bad, J^2/4 := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ T ∈ bad, (mixture a p T-J)^2 := sum_le_sum hmix
        _ ≤ ∑ T : α → Bool, (mixture a p T-J)^2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ _ := hvar.trans (mul_le_mul_of_nonneg_left (exp_le_four_pow k) (by positivity))
    change (bad.card:ℝ)*J ≤ _
    apply le_of_mul_le_mul_right _ hpos
    linarith
  · have hj : (Fintype.card ι:ℝ) = 0 := le_antisymm (le_of_not_gt hpos) hJ
    rw [hj,mul_zero]
    positivity

end
end TensorLimits.Tails
