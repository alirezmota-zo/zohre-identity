import Capacity.Expand
import Capacity.Count
import Capacity.Small
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic

/-!
# The line coefficient and the binary witness of Lemma 3.1

The list of integers indexed by subsets is the list of coefficients of a
squarefree form. Its value is the mixed partial at the empty set. The
polynomial `along` restricts that form to a line in a specified direction.
-/

namespace Capacity
open Finset Polynomial

variable {m d p a r L : ℕ}

/-- Evaluate the form over the complex polynomial ring at x + X Φ(u). -/
noncomputable def along (c : Finset (Fin m) → ℤ) (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (x : Fin m → ℂ) (u : Fin p → ℂ) : Polynomial ℂ :=
  jet (fun A => C (c A : ℂ)) ∅
    ((fun i => C (x i)) +
      fun i => X * C (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u (Φ i)))

private theorem scale_jet {R : Type*} [CommRing R] (c : Finset (Fin m) → R)
    (hc : ∀ A, A.card ≠ d → c A = 0) (I : Finset (Fin m)) (v : Fin m → R) :
    jet (fun A => C (c A)) I (fun i => X * C (v i)) =
      C (jet c I v) * X^(d-I.card) := by
  unfold jet
  rw [map_sum, sum_mul]
  refine sum_congr rfl ?_
  intro A hA
  by_cases hd : A.card = d
  · have hsub : I ⊆ A := (mem_filter.mp hA).2
    rw [prod_mul_distrib, prod_const, card_sdiff_of_subset hsub, hd,
        map_mul, map_prod, mul_assoc, mul_comm (X^(d-I.card))]
  · simp [hc A hd]

/-- Vanishing of the symbolic mixed partials implies the stated coefficient
identity after evaluation at every complex parameter and base point. -/
theorem coeff_along_zero (c : Finset (Fin m) → ℤ) (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (hc : ∀ A, A.card ≠ d → c A = 0)
    (hjet : ∀ I : Finset (Fin m), I.card = d-r →
      jet (fun A => MvPolynomial.C (c A)) I Φ = 0)
    (hr : 0 < r) (x : Fin m → ℂ) (u : Fin p → ℂ) : (along c Φ x u).coeff r = 0 := by
  let v := fun i => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u (Φ i)
  let c' := fun A => (c A : ℂ)
  have hc' : ∀ A, A.card ≠ d → c' A = 0 := by
    intro A h
    simp [c', hc A h]
  have hdir (I : Finset (Fin m)) (hi : I.card = d-r) : jet c' I v = 0 := by
    have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u) (hjet I hi)
    simpa only [jet, map_sum, map_mul, map_prod, MvPolynomial.eval₂Hom_C,
      Int.coe_castRingHom, map_zero, c', v] using h
  unfold along
  rw [add_comm, jet_add, jet, Polynomial.finset_sum_coeff]
  refine sum_eq_zero fun I _ => ?_
  change coeff (jet (fun A => C (c' A)) I (fun i => X * C (v i)) *
    ∏ i ∈ I \ ∅, C (x i)) r = 0
  rw [scale_jet c' hc', ← map_prod, mul_comm _ (C _), coeff_C_mul, coeff_C_mul_X_pow]
  by_cases heq : r = d-I.card
  · rw [if_pos heq, hdir I (by omega), mul_zero]
  · rw [if_neg heq, mul_zero]

/-- At the indicator of a monomial support, just its own coefficient
survives, since every monomial has the same degree. -/
theorem binary_unit (c : Finset (Fin m) → ℤ) (hc : ∀ A, A.card ≠ d → c A = 0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (hne : ∃ A, c A ≠ 0) :
    ∃ z : Fin m → Bool, |jet c ∅ (fun i => if z i then 1 else 0)| = 1 := by
  obtain ⟨S,hS⟩ := hne
  have hs : S.card = d := by by_contra h; exact hS (hc S h)
  refine ⟨fun i => decide (i ∈ S), ?_⟩
  simp only [jet, empty_subset, sdiff_empty, decide_eq_true_eq]
  rw [sum_eq_single S]
  · rw [prod_eq_one (fun i hi => if_pos hi), mul_one]
    have hu : (c S).natAbs = 1 := by specialize hn S; omega
    rw [← Int.natCast_natAbs, hu, Nat.cast_one]
  · intro A _ hAS
    by_cases ha : A.card = d
    · have hsub : ¬ A ⊆ S := by
        intro h
        exact hAS (eq_of_subset_of_card_le h (by omega))
      obtain ⟨i,hi,hout⟩ := not_subset.mp hsub
      rw [prod_eq_zero hi (by simp [hout]), mul_zero]
    · simp [hc A ha]
  · simp

/-- Lemma 3.1, including the univariate coefficient of order r and an
integer evaluation of absolute value one at a Boolean vector. -/
theorem lemma_3_1 (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (hdeg : ∀ i, (Φ i).totalDegree ≤ a)
    (hnorm : ∀ i, ∑ v ∈ (Φ i).support, ((Φ i).coeff v).natAbs ≤ 2^p)
    (hm : m = 4*d) (hr : r = 8*p*L)
    (hL : 1 ≤ L) (ha : a+1 ≤ 2^L) (hmp : m ≤ 2^p) (hp : 2 ≤ p) (hd : r ≤ d) :
    ∃ c : Finset (Fin m) → ℤ,
      (∃ A, c A ≠ 0) ∧
      (∀ A, (c A).natAbs ≤ 1) ∧
      (∀ A, A.card ≠ d → c A = 0) ∧
      (∀ (x : Fin m → ℂ) (u : Fin p → ℂ), (along c Φ x u).coeff r = 0) ∧
      ∃ z : Fin m → Bool, |jet c ∅ (fun i => if z i then 1 else 0)| = 1 := by
  obtain ⟨c,hne,hn,hc,hjet⟩ := small Φ hdeg hnorm hd (count_lt hm hr hL ha hmp hp hd)
  have hrp : 0 < r := by rw [hr]; positivity
  exact ⟨c,hne,hn,hc,coeff_along_zero c Φ hc hjet hrp,binary_unit c hc hn hne⟩

end Capacity
