import Geometry.Tails

/-! # Majority votes on independent fibres

All probabilities are written as counts on finite sets. A flip at one
coordinate pairs the two signs in the second and fourth moments.
-/
namespace TensorLimits.Tails
noncomputable section
open Real Finset
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α]

private def vote (s : Finset α) (p T : α → Bool) : ℝ :=
  ∑ i ∈ s, if T i = p i then (1:ℝ) else -1

private lemma vote_pair (s : Finset α) (p : α → Bool) (i : α) (hi : i ∉ s)
    (k : ℕ) :
    2 * (∑ T : α → Bool, vote (insert i s) p T ^ k) =
    ∑ T : α → Bool, ((vote s p T + 1) ^ k + (vote s p T - 1) ^ k) := by
  let flip := fun T : α → Bool => Function.update T i (!T i)
  have inv : Function.Involutive flip := by
    intro T
    simp [flip,Function.update_idem]
  have keep (T : α → Bool) : vote s p (flip T) = vote s p T := by
    apply sum_congr rfl
    intro j hj
    have h : j ≠ i := by rintro rfl; contradiction
    simp [flip,h]
  have he := Equiv.sum_comp (inv.toPerm flip) (fun T => vote (insert i s) p T ^ k)
  change (∑ T, vote (insert i s) p (flip T)^k) = _ at he
  rw [two_mul]
  calc
    _ = (∑ T, vote (insert i s) p (flip T)^k) + ∑ T, vote (insert i s) p T ^ k :=
      by rw [he]
    _ = _ := by
      rw [←Finset.sum_add_distrib]
      apply sum_congr rfl
      intro T _
      have had (U : α → Bool) : vote (insert i s) p U =
          (if U i = p i then (1:ℝ) else -1) + vote s p U := by
        unfold vote
        rw [sum_insert hi]
      rw [had,had,keep,show flip T i = !T i by simp [flip]]
      cases T i <;> cases p i <;> simp <;> ring

private lemma vote_moments (s : Finset α) (p : α → Bool) :
    (∑ T : α → Bool, vote s p T ^ 2) = (2:ℝ)^Fintype.card α * s.card ∧
    (∑ T : α → Bool, vote s p T ^ 4) =
      (2:ℝ)^Fintype.card α * (3*(s.card:ℝ)^2 - 2*s.card) := by
  induction s using Finset.induction_on with
  | empty => simp [vote]
  | insert i s hi ih =>
    have h2 := vote_pair s p i hi 2
    have h4 := vote_pair s p i hi 4
    have sq (x : ℝ) : (x+1)^2+(x-1)^2 = 2*x^2 + 2 := by ring
    have fourth (x : ℝ) : (x+1)^4+(x-1)^4 = 2*x^4+12*x^2+2 := by ring
    simp only [sq,fourth,Finset.sum_add_distrib,← Finset.mul_sum,ih.1,ih.2,
      Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat] at h2 h4
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [h2]
    · linarith only [h4]

theorem score_moments (p : α → Bool) :
    (∑ T : α → Bool, score p T ^ 2) = (2:ℝ)^Fintype.card α * Fintype.card α ∧
    (∑ T : α → Bool, score p T ^ 4) =
      (2:ℝ)^Fintype.card α * (3*(Fintype.card α:ℝ)^2 - 2*Fintype.card α) := by
  simpa only [vote,score,card_univ] using vote_moments univ p

/-- A quartic minorant of the threshold event avoids division by the fibre size. -/
theorem many_majorities_strong (p : α → Bool) :
    3 * (2:ℝ)^Fintype.card α ≤ 16 * ((Finset.univ.filter
      (fun T : α → Bool => (Fintype.card α : ℝ) ≤ 4 * (score p T)^2)).card : ℝ) := by
  let F : ℝ := Fintype.card α
  by_cases hz : Fintype.card α = 0
  · have hall (T : α → Bool) : (Fintype.card α : ℝ) ≤ 4 * (score p T)^2 := by
      rw [hz,Nat.cast_zero]
      positivity
    rw [filter_true_of_mem (fun T _ => hall T), card_univ,Fintype.card_fun,Fintype.card_bool,hz]
    norm_num
  have hF : 0 < F := by unfold F; exact_mod_cast Nat.pos_of_ne_zero hz
  have minor (x : ℝ) : 8*F*x^2-2*F^2-x^4 ≤ 16*F^2*(if F ≤ 4*x^2 then 1 else 0) := by
    split
    · linarith only [sq_nonneg (x^2-4*F),sq_nonneg F]
    · rename_i h
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hF.le,sq_nonneg (x^2)]
  have hs := sum_le_sum (s:=univ) (fun T _ => minor (score p T))
  obtain ⟨h2,h4⟩ := score_moments p
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,h2,h4,sum_const,card_univ,
    Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    Finset.sum_boole] at hs
  apply le_of_mul_le_mul_left _ (show 0 < F^2 by positivity)
  unfold F at *
  have hh := mul_nonneg (show 0 ≤ (2:ℝ)^Fintype.card α by positivity) hF.le
  linarith only [hs,hh]

theorem many_majorities (p : α → Bool) :
    (2:ℝ)^Fintype.card α ≤ 16 * ((Finset.univ.filter
      (fun T : α → Bool => (Fintype.card α : ℝ) ≤ 4 * (score p T)^2)).card : ℝ) := by
  exact le_trans (by linarith only [show 0 < (2:ℝ)^Fintype.card α by positivity])
    (many_majorities_strong p)

end
end TensorLimits.Tails
