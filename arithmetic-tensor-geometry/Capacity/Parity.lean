import Capacity.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Isolating one squarefree monomial

A binary vector supported on a nonzero monomial evaluates the homogeneous
form to that coefficient. This unit stays nonzero modulo every integer
w ≥ 2, even when the choice of w depends on the binary vector.
-/

namespace Capacity
open Finset

private theorem jet_cast {m : ℕ} {R : Type*} [CommRing R]
    (c : Finset (Fin m) → ℤ) (x : Fin m → ℤ) :
    (↑(jet c ∅ x) : R) = jet (fun A => (c A : R)) ∅ (fun i => (x i : R)) := by
  simp only [jet, Int.cast_sum, Int.cast_mul, Int.cast_prod]

/-- The support of any nonzero monomial gives a labelling whose evaluation
stays nonzero under all shifts by multiples of any modulus w ≥ 2. -/
theorem jet_modulus {m d : ℕ} (c : Finset (Fin m) → ℤ)
    (hc : ∀ A, A.card ≠ d → c A = 0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (hne : ∃ A, c A ≠ 0) :
    ∃ z : Fin m → Bool, ∀ w : ℕ, 2 ≤ w → ∀ G : Fin m → ℤ,
      1 ≤ |jet (fun A => (c A : ℝ)) ∅ (fun i => (if z i then 1 else 0) + (w : ℝ) * (G i : ℝ))| := by
  obtain ⟨S,hS⟩ := hne
  have hs : S.card = d := by by_contra h; exact hS (hc S h)
  let z (i : Fin m) := decide (i ∈ S)
  refine ⟨z, fun w hw G => ?_⟩
  letI : Fact (1 < w) := ⟨hw⟩
  let x (i : Fin m) : ℤ := (if z i then 1 else 0) + (w : ℤ) * G i
  have hmod (i : Fin m) : (x i : ZMod w) = if i ∈ S then 1 else 0 := by
    simp [x, z, apply_ite]
  have heval : (↑(jet c ∅ x) : ZMod w) = c S := by
    rw [jet_cast]
    simp only [jet, empty_subset, sdiff_empty, hmod]
    rw [sum_eq_single S]
    · rw [prod_eq_one (fun i hi => if_pos hi), mul_one]
    · intro A _ hAS
      by_cases ha : A.card = d
      · have hsub : ¬ A ⊆ S := by
          intro h
          exact hAS (eq_of_subset_of_card_le h (by omega))
        obtain ⟨i,hi,hout⟩ := not_subset.mp hsub
        rw [prod_eq_zero hi (by simp [hout]), mul_zero]
      · simp [hc A ha]
    · simp
  have hnon : (↑(c S) : ZMod w) ≠ 0 := by
    have hcases : c S = 1 ∨ c S = -1 := by specialize hn S; omega
    rcases hcases with h | h <;> simp [h]
  have hint : jet c ∅ x ≠ 0 := by
    intro h
    exact hnon (by rw [← heval, h, Int.cast_zero])
  have hone : 1 ≤ |jet c ∅ x| := by
    have hpos := abs_pos.mpr hint
    omega
  have hreal : 1 ≤ |(↑(jet c ∅ x) : ℝ)| := by exact_mod_cast hone
  rw [jet_cast] at hreal
  simpa [x, apply_ite] using hreal

/-- Specialization to the original even shifts. -/
theorem jet_odd {m d : ℕ} (c : Finset (Fin m) → ℤ)
    (hc : ∀ A, A.card ≠ d → c A = 0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (hne : ∃ A, c A ≠ 0) :
    ∃ z : Fin m → Bool, ∀ G : Fin m → ℤ,
      1 ≤ |jet (fun A => (c A : ℝ)) ∅ (fun i => (if z i then 1 else 0) + 2 * (G i : ℝ))| := by
  obtain ⟨z, hz⟩ := jet_modulus c hc hn hne
  exact ⟨z, by simpa only [Nat.cast_ofNat] using hz 2 le_rfl⟩

end Capacity
