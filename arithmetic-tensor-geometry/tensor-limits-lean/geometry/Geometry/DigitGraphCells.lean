import Geometry.DigitGraphRows

/-! Reading the grid construction as an actual graph at a fixed even
modulus, with the same graph and masks for the entire shattered set. -/
namespace TensorLimits.DigitGraph
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount TensorLimits.Precision
open TensorLimits.Rounding
open Finset
open scoped Classical
noncomputable section

variable {D R C b r h : ℕ} {w : ℤ} {K : ℚ}

def select (i : Fin D) (e : Edge R C) : Bool :=
  decide (i.val < R*C ∧ i.val/C = e.1.val ∧ i.val%C = e.2.val)

def factor (w : ℤ) (h : ℕ) (e : Edge R C) : ℚ :=
  (w:ℚ)*(2^h : ℚ)^e.2.val

theorem read_selected (m : Edge R C → ℤ) (k : Edge R C → ℚ)
    (he : ∀ e, factor w h e = k e * 2^(m e)) (a : ℕ → ℚ) (i : Fin D)
    (f : Fin (R+1) → ℚ)
    (hf : Circuit (dag m) (masked k select i) (fun l => a l.val) f) :
    f (graph m).root = if i.val < R*C then readout w h R C a i.val else 0 := by
  change f (Fin.last R) = _
  rw [root_eval m _ _ _ hf]
  by_cases hi : i.val < R*C
  · have hp : 0 < C := Nat.pos_of_ne_zero (by intro h; simp [h] at hi)
    have hrow := (Nat.div_lt_iff_lt_mul hp).mpr hi
    let e : Edge R C := (⟨i.val/C,hrow⟩,⟨i.val%C,Nat.mod_lt _ hp⟩)
    rw [if_pos hi,readout,if_pos hrow,sum_eq_single e]
    · have hx : select i e = true := by simp [select,hi,e]
      rw [masked,if_pos hx,← he e]
      rfl
    · intro p _ hp'
      have hx : select i p ≠ true := by
        intro ht
        obtain ⟨_,hr,hc⟩ := of_decide_eq_true ht
        exact hp' (Prod.ext (Fin.ext hr.symm) (Fin.ext hc.symm))
      simp [masked,hx]
    · simp
  · rw [if_neg hi]
    apply sum_eq_zero
    intro e _
    simp [masked,select,hi]

theorem precision_attained (D S R C b r : ℕ) (hs : R+1 ≤ S) (hw : 2 ≤ w)
    (hh : 0 < h) (hk : 0 < K) (hK : (w:ℚ)*K ≤ 2^h) (hc : h*C ≤ min b r) :
    Attained D S (min D (R*C)) b r w K := by
  have hn (e : Edge R C) : factor w h e ≠ 0 := by
    have hw' : 0 < (w:ℚ) := by exact_mod_cast (by omega : 0 < w)
    unfold factor
    positivity
  obtain ⟨m,k,hk',he⟩ := coefficient_data (factor w h) hn
  refine ⟨min_le_left _ _,R+1,hs,Edge R C,Fin R,inferInstance,inferInstance,graph m,
    dag m,k,select,hk',?_⟩
  intro t
  obtain ⟨a,ha,hg,ho⟩ := precision_cells hw hh hk hK R C b r hc t
  let F := fun i : Fin D => if i.val < R*C then t i.val else false
  refine ⟨F,⟨fun i => a i.val,grid_depth _ _ _ ?_,?_⟩,?_⟩
  · intro e
    rw [← he]
    exact ha e.1.val e.2.val
  · intro i
    obtain ⟨f,hf⟩ := circuit_exists (dag m) (masked k select i) (fun l => a l.val)
    refine ⟨f,hf,?_⟩
    rw [read_selected m k he a i f hf]
    by_cases hi : i.val < R*C
    · rw [if_pos hi,show F i = t i.val from if_pos hi]
      exact ⟨hg _,ho _ hi⟩
    · rw [if_neg hi,show F i = false from if_neg hi]
      refine ⟨⟨0,by simp⟩,0,?_⟩
      simp [hk.le]
  · intro i hi
    exact if_pos (lt_of_lt_of_le hi (min_le_right _ _))

end
end TensorLimits.DigitGraph
