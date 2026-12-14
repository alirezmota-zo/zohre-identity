import Geometry.ActiveRecords
import TensorLimits.Refined

/-! # Minimum and low-slack faces (§9.7).
The active vertices are fixed. Inactive edges are assigned the strict
inequality -1 ≤ 0, so only enabled edges can be tight. -/
namespace TensorLimits.GraphCount
noncomputable section
open TensorLimits.Records TensorLimits.Depth
open scoped Classical

variable {E I : Type} {d : ℕ} {g : Graph (Fin d) E I}

def minima (P : Profile g) : Set E := {e | Enabled P e ∧ edgeSlack P e = 0}

def low (B : ℤ) (P : Profile g) : Set E :=
  {e | Enabled P e ∧ edgeSlack P e = edgeSlack P e % B}

private def rhs (P : Profile g) (r : E → ℤ) (e : E) : ℝ :=
  if Enabled P e then ↑(r e - g.coeff e) else -1

private lemma zero_vec : Faces.realVec (0 : Fin d → ℤ) = 0 := by
  ext
  simp [Faces.realVec]

private theorem level_feasible {P Q : Profile g} (r : E → ℤ)
    (hr : ∀ e, Enabled P e → r e ≤ edgeSlack Q e) :
    Faces.feasible (coeffVec P) (rhs P r) (Faces.realVec Q.m) := by
  intro e
  by_cases he : Enabled P e
  · have ht : 0 ≤ tau g P.t e := he
    have hl := hr e he
    rw [coeffVec,rhs,if_pos ht,if_pos he,normal_val]
    unfold edgeSlack at hl
    exact_mod_cast (show r e - g.coeff e ≤ mass Q.m (g.kids e) - Q.m (g.src e) by omega)
  · have ht : ¬ 0 ≤ tau g P.t e := he
    rw [coeffVec,rhs,if_neg ht,if_neg he,zero_vec,map_zero]
    norm_num

private theorem level_active {P Q : Profile g} (h : Shared P Q) (r : E → ℤ) :
    Faces.active (coeffVec P) (rhs P r) (Faces.realVec Q.m) =
      {e | Enabled Q e ∧ edgeSlack Q e = r e} := by
  ext e
  change rhs P r e = Faces.val (Faces.realVec Q.m) (Faces.realVec (coeffVec P e)) ↔ _
  by_cases he : Enabled P e
  · have ht : 0 ≤ tau g P.t e := he
    have hq : Enabled Q e := (enabled_iff h e).mp he
    rw [coeffVec,rhs,if_pos ht,if_pos he,normal_val,Int.cast_inj]
    simp only [Set.mem_setOf_eq,hq,true_and,edgeSlack]
    omega
  · have ht : ¬ 0 ≤ tau g P.t e := he
    have hq : ¬ Enabled Q e := fun hq => he ((enabled_iff h e).mpr hq)
    rw [coeffVec,rhs,if_neg ht,if_neg he,zero_vec,map_zero]
    simp [hq]

private theorem level_count [Fintype E] (P : Profile g) (r : E → ℤ) :
    ∃ s : Finset (Set E), s.card ≤ 2^(5*d) ∧
      ∀ Q, Shared P Q → (∀ e, Enabled P e → r e ≤ edgeSlack Q e) →
        {e | Enabled Q e ∧ edgeSlack Q e = r e} ∈ s := by
  let S := {A : Set E | ∃ x, Faces.feasible (coeffVec P) (rhs P r) x ∧
    Faces.active (coeffVec P) (rhs P r) x = A}
  have hn : ∀ e, Faces.radius (coeffVec P e) ≤ 3 := by
    intro e
    unfold coeffVec
    split
    · exact (normal_radius _ _).trans (Nat.succ_le_succ (g.arity e))
    · simp [Faces.radius]
  refine ⟨S.toFinset,?_,?_⟩
  · simpa [S,Set.ncard_eq_toFinset_card'] using Faces.sparse_faces (coeffVec P) (rhs P r) 3 hn
  · intro Q h hr
    exact Set.mem_toFinset.mpr ⟨_,level_feasible r hr,level_active h r⟩

theorem minima_count [Fintype E] (P : Profile g) :
    ∃ s : Finset (Set E), s.card ≤ 2^(5*d) ∧ ∀ Q, Shared P Q → minima Q ∈ s := by
  obtain ⟨s,hs,hm⟩ := level_count P (fun _ => 0)
  exact ⟨s,hs,fun Q h => hm Q h (fun e he => slack_nonneg Q e ((enabled_iff h e).mp he))⟩

theorem low_count [Fintype E] (P : Profile g) (B : ℤ) (hb : 0 < B) :
    ∃ s : Finset (Set E), s.card ≤ 2^(5*d) ∧ ∀ Q, Shared P Q →
      (∀ e, Enabled P e → edgeSlack P e % B = edgeSlack Q e % B) → low B Q ∈ s := by
  obtain ⟨s,hs,hm⟩ := level_count P (fun e => edgeSlack P e % B)
  refine ⟨s,hs,?_⟩
  intro Q h he
  have bound (e : E) (ha : Enabled P e) : edgeSlack P e % B ≤ edgeSlack Q e := by
    rw [he e ha]
    by_cases hlt : edgeSlack Q e < B
    · exact le_of_eq (Int.emod_eq_of_lt (slack_nonneg Q e ((enabled_iff h e).mp ha)) hlt)
    · exact (Int.emod_lt_of_pos (edgeSlack Q e) hb).le.trans (le_of_not_gt hlt)
  have heq : low B Q = {e | Enabled Q e ∧ edgeSlack Q e = edgeSlack P e % B} := by
    ext e
    by_cases ha : Enabled Q e
    · simp [low,ha,he e ((enabled_iff h e).mpr ha)]
    · simp [low,ha]
  rw [heq]
  exact hm Q h bound

end
end TensorLimits.GraphCount
