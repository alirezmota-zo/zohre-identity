import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SDiff

/-! The mixed partial indexed by I of a multiaffine polynomial in squarefree coordinates. -/
namespace Capacity
open Finset

def jet {m : ℕ} {R : Type*} [CommRing R] (c : Finset (Fin m) → R) (I : Finset (Fin m))
    (x : Fin m → R) : R :=
  ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun A => I ⊆ A),
    c A * ∏ i ∈ A \ I, x i

end Capacity
