import Geometry.Extensions
import TensorLimits.Precision

/-! Fixed graphs and sets of complete labels for Theorem 9.7. -/
namespace TensorLimits.DigitGraph
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount
open TensorLimits.Rounding
noncomputable section
open scoped Classical

variable {A E I : Type} {d : ℕ} {g : Graph (Fin d) E I}

/-- Every position has an actual reading at the specified parameters. -/
def complete (G : DAG g) (k : E → ℚ) (mask : A → E → Bool) (w : ℤ) (K : ℚ)
    (b r : ℕ) : Set (A → Bool) :=
  {F | ∃ x : I → ℚ, AtDepth g k x r ∧ ∀ a, ∃ f : Fin d → ℚ,
    Circuit G (masked k mask a) x f ∧ Grid b (f g.root) ∧ Reads (f g.root) (F a) w K}

/-- A single graph on at most S vertices shatters the first m positions
by varying only its leaf values. All D positions are readable. -/
def Attained (D S m b r : ℕ) (w : ℤ) (K : ℚ) : Prop :=
  m ≤ D ∧ ∃ d ≤ S, ∃ (E I : Type) (_ : Fintype E) (_ : Fintype I)
    (g : Graph (Fin d) E I) (G : DAG g) (k : E → ℚ) (mask : Fin D → E → Bool),
    (∀ e, Valuation (k e) 0) ∧ ∀ t : ℕ → Bool, ∃ F ∈ complete G k mask w K b r,
      ∀ i : Fin D, i.val < m → F i = t i.val

end
end TensorLimits.DigitGraph
