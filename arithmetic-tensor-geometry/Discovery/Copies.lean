import Discovery.Wires
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Direct sums preserve the relative squared Frobenius error.
An active multi-index is recovered from its common block number and
its original label assignment. The argument also works for zero blocks. -/

namespace Discovery.Copies
open Finset
open scoped Classical
noncomputable section

def same {V B : Type} (x : V → B) : Prop := ∀ v w, x v = x w

variable {V A : Type} {L : ℕ}

def copies {K : Type} [Zero K] (Z : (V → A) → K) (x : V → Fin L × A) : K :=
  if same (fun v => (x v).1) then Z (fun v => (x v).2) else 0

theorem same_iff (x : V → Fin L × A) :
    same x ↔ same (fun v => (x v).1) ∧ same (fun v => (x v).2) := by
  constructor
  · intro h
    exact ⟨fun v w => congrArg Prod.fst (h v w), fun v w => congrArg Prod.snd (h v w)⟩
  · rintro ⟨h₁,h₂⟩ v w
    exact Prod.ext (h₁ v w) (h₂ v w)

variable [Fintype V] [Fintype A] [Nonempty V]

theorem energy (L : ℕ) (E : (V → A) → ℝ) :
    (∑ x : V → Fin L × A, (copies E x)^2) = L * ∑ y, (E y)^2 := by
  let v₀ : V := Classical.arbitrary V
  let active : Finset (V → Fin L × A) :=
    univ.filter (fun x => same (fun v => (x v).1))
  calc
    _ = ∑ x ∈ active, (copies E x)^2 := by
      symm
      refine sum_subset active.subset_univ ?_
      intro x _ hx
      have h : ¬same (fun v => (x v).1) :=
        fun hn => hx (mem_filter.mpr ⟨mem_univ _, hn⟩)
      simp [copies, h]
    _ = ∑ p : Fin L × (V → A), (E p.2)^2 := by
      refine sum_bij' (fun x _ => ((x v₀).1, fun v => (x v).2))
        (fun p _ v => (p.1, p.2 v)) ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ => mem_univ _
      · exact fun _ _ => mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
      · intro x hx
        have h : same (fun v => (x v).1) := (mem_filter.mp hx).2
        funext v
        exact Prod.ext (h v₀ v) rfl
      · intro p _
        rfl
      · intro x hx
        have h : same (fun v => (x v).1) := (mem_filter.mp hx).2
        simp [copies, h]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end Discovery.Copies
