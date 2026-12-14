import Upper.Construction
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Binary incidence tensors

A column specifies a subset of the labels. The target is one precisely
when all first-site inputs belong to the subset chosen by the last site.
The first d sites share a table within each summand, as in the diagonal
model. The target is rational and the matrix is over the two-element field.
-/

namespace Discovery.Binary
open ArithmeticBlock

abbrev Table (N : ℕ) := Matrix (Fin N) (Fin N) (ZMod 2)

def target {N d : ℕ} (A : Table N) (x : Fin d → Fin N) (y : Fin N) : ℚ :=
  if ∀ i, A (x i) y = 1 then 1 else 0

def Wireless {N : ℕ} (A : Table N) (n d M b q : ℕ) : Prop :=
  ∃ (u v : Fin M → Fin N → ℚ)
    (G E : (Fin d → Fin N) → Fin N → ℚ),
    (∀ (x : Fin d → Fin N) (y : Fin N),
      let Z := ∑ t, (∏ i, u t (x i)) * v t y
      target A x y = Z + G x y + E x y ∧
      OnGrid b Z ∧ Divisible q (G x y) ∧ |E x y| ≤ ((2 : ℚ)^(q+(d+1)*n))⁻¹) ∧
    (∑ x, ∑ y, E x y ^ 2) * (2 : ℚ)^((d+2)*n) ≤ (N:ℚ)

end Discovery.Binary
