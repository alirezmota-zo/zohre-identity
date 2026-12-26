import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Integer interpolation along a fibre

Each row records one label per writing site. We use the surjectivity
form of full row rank of its incidence matrix over the two-element
field. Lifting one bit at a time avoids choosing an odd minor.
-/
namespace Descending
open Finset

variable {I S Z : Type} [Fintype S]

def rowSum (x : I → S → Z) (D : S → Z → ℤ) (i : I) : ℤ :=
  ∑ s, D s (x i s)

/-- Every assignment of bits to the chosen rows admits a solution modulo two. -/
def Independent (x : I → S → Z) (p : I → Prop) : Prop :=
  ∀ g : I → ℤ, ∃ c : S → Z → ℤ, ∀ i, p i → (2 : ℤ) ∣ rowSum x c i - g i

theorem update_sum (x : I → S → Z) (u v : S → Z → ℤ) (a : ℤ) (i : I) :
    rowSum x (fun s z => u s z + a * v s z) i = rowSum x u i + a * rowSum x v i := by
  simp only [rowSum, sum_add_distrib, mul_sum]

theorem lift_bits {x : I → S → Z} {p : I → Prop} (h : Independent x p)
    (f : ℕ) (g : I → ℤ) :
    ∃ c : S → Z → ℤ, ∀ i, p i → (2 : ℤ)^f ∣ rowSum x c i - g i := by
  induction f with
  | zero => exact ⟨fun _ _ => 0, fun _ _ => by simp⟩
  | succ f ih =>
    obtain ⟨u,hu⟩ := ih
    let a := (2 : ℤ)^f
    let d := fun i => (rowSum x u i - g i) / a
    obtain ⟨v,hv⟩ := h (fun i => -d i)
    refine ⟨fun s z => u s z + a * v s z, ?_⟩
    intro i hi
    obtain ⟨t,ht⟩ := hv i hi
    have he : rowSum x u i - g i = a * d i := (Int.mul_ediv_cancel' (hu i hi)).symm
    rw [update_sum, pow_succ]
    refine ⟨t, ?_⟩
    change _ = a * 2 * t
    calc
      _ = (rowSum x u i - g i) + a * rowSum x v i := by ring
      _ = a * (rowSum x v i - -d i) := by rw [he]; ring
      _ = _ := by rw [ht]; ring

theorem digit_solution {x : I → S → Z} {p : I → Prop} (h : Independent x p)
    (f : ℕ) (g : I → ℤ) :
    ∃ c : S → Z → ℤ, (∀ s z, 0 ≤ c s z ∧ c s z < (2 : ℤ)^f) ∧
      ∀ i, p i → (2 : ℤ)^f ∣ rowSum x c i - g i := by
  obtain ⟨u,hu⟩ := lift_bits h f g
  let B := (2 : ℤ)^f
  have hb : 0 < B := pow_pos (by decide : (0:ℤ) < 2) _
  refine ⟨fun s z => u s z % B, fun s z =>
    ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩, ?_⟩
  intro i hi
  rw [← Int.modEq_iff_dvd]
  apply (Int.modEq_iff_dvd.mpr (hu i hi)).trans
  unfold rowSum
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro s _
  exact (Int.mod_modEq _ _).symm.dvd

#print axioms update_sum
#print axioms lift_bits
#print axioms digit_solution
end Descending
