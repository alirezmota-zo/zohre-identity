import Geometry.FibreCode

/-! Splitting target tables by addresses and adding their signed agreements. -/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Tails Finset
open scoped Classical
noncomputable section

def fibreTable (d j : ℕ) : (Input (d+j) → Bool) ≃ (Input d → Input j → Bool) :=
  ((fibreEquiv d j).arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

variable {d j : ℕ}

lemma score_global (T : Input (d+j) → Bool) (P : Input d → Input j → Bool) :
    score (fun x => P («prefix» x) (suffix x)) T =
      ∑ u, score (P u) (fibreTable d j T u) := by
  let e := fibreEquiv d j
  let g := fun u : Input d × Input j =>
    if T (e.symm u) = P u.1 u.2 then (1:ℝ) else -1
  have h := e.sum_comp g
  rw [Fintype.sum_prod_type] at h
  unfold g at h
  simp only [Equiv.symm_apply_apply] at h
  exact h

lemma score_flip {α : Type} [Fintype α] (F T : α → Bool) :
    score (fun x => !(F x)) T = - score F T := by
  rw [score,score,←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  cases F x <;> cases T x <;> simp

lemma score_orient {α : Type} [Fintype α] (F T : α → Bool) :
    ∃ b : Bool, score (fun x => if b then !(F x) else F x) T = |score F T| := by
  rcases le_total 0 (score F T) with h|h
  · exact ⟨false,(abs_of_nonneg h).symm⟩
  · exact ⟨true,(score_flip _ _).trans (abs_of_nonpos h).symm⟩

end
end TensorLimits.BooleanPrediction
