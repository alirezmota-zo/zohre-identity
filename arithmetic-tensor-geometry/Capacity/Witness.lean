import Capacity.Small
import Capacity.Parity
import Capacity.Count
import Capacity.Propagate
import Mathlib.Analysis.Complex.Basic

/-!
# Witnesses on complex border images

The defining equations of the jets are continuous in the output, so it is
enough for the grid point to belong to the closure of the sums. Individual
approximants and parameters have no grid or size condition.
-/
namespace Capacity
open Finset MvPolynomial
noncomputable section

variable {m p a d r M L : ℕ}

/-- A fixed polynomial parametrisation evaluated at a complex point. -/
def value (Φ : Fin m → MvPolynomial (Fin p) ℤ) (u : Fin p → ℂ) : Fin m → ℂ :=
  fun i => eval₂Hom (Int.castRingHom ℂ) u (Φ i)

/-- All limits of sums with M independent complex parameter tuples. -/
def border (Φ : Fin m → MvPolynomial (Fin p) ℤ) (M : ℕ) : Set (Fin m → ℂ) :=
  closure (Set.range (fun u : Fin M → Fin p → ℂ => ∑ j, value Φ (u j)))

/-- Homogeneity also transfers the jet equations to the negated grid point. -/
theorem jet_neg (c : Finset (Fin m) → ℤ)
    (hc : ∀ A, A.card ≠ d → c A = 0)
    (I : Finset (Fin m)) (Z : Fin m → ℝ) :
    jet (fun A => (c A : ℝ)) I (-Z) =
      (-1:ℝ)^(d-I.card)*jet (fun A => (c A : ℝ)) I Z := by
  unfold jet
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro A hA
  by_cases h : A.card = d
  · simp only [Pi.neg_apply, prod_neg, card_sdiff_of_subset (mem_filter.mp hA).2, h]
    ring
  · simp [hc A h]

theorem jet_cont (c : Finset (Fin m) → ℤ) (I : Finset (Fin m)) :
    Continuous (jet (fun A => (c A : ℂ)) I) := by
  unfold jet
  fun_prop

theorem border_drop (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (c : Finset (Fin m) → ℤ) (hc : ∀ A, A.card ≠ d → c A = 0)
    (hr : 1 ≤ r) (hd : r ≤ d)
    (hjet : ∀ I : Finset (Fin m), I.card = d-r →
      jet (fun A => MvPolynomial.C (c A)) I Φ = 0)
    (Z : Fin m → ℝ) (hZ : (fun i => (Z i : ℂ)) ∈ border Φ M)
    (I : Finset (Fin m)) (hi : I.card + M*(r-1) < d) :
    jet (fun A => (c A : ℝ)) I Z = 0 := by
  have h : jet (fun A => (c A : ℂ)) I (fun i => (Z i : ℂ)) = 0 := by
    refine closure_minimal ?_ (isClosed_eq (jet_cont c I) continuous_const) hZ
    rintro _ ⟨u, rfl⟩
    refine jet_drop_sum (fun A => (c A : ℂ)) (fun j => value Φ (u j))
      (fun A ha => by simp [hc A ha]) hr hd ?_ I hi
    intro j J hj
    have h := congrArg (eval₂Hom (Int.castRingHom ℂ) (u j)) (hjet J hj)
    simpa only [jet, value, map_sum, map_mul, map_prod, eval₂Hom_C,
      Int.coe_castRingHom, map_zero] using h
  apply Complex.ofReal_eq_zero.mp
  simpa only [jet, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_intCast] using h

end
end Capacity
