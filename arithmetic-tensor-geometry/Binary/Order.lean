import Binary.Model
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A threshold example

The last input is a common upper bound for all earlier inputs.
Each column encodes an initial segment of the finite linear order.
-/

namespace Discovery.Binary

def orderTable (N : ℕ) : Table N :=
  Matrix.of fun i j => if i ≤ j then 1 else 0

/-- The incidence matrix of the order has ones on the diagonal. -/
theorem order_det (N : ℕ) : (orderTable N).det = 1 := by
  have h : (orderTable N).BlockTriangular id := by
    intro i j hji
    exact if_neg (not_le_of_gt (show j < i from hji))
  rw [Matrix.det_of_upperTriangular h]
  simp [orderTable]

/-- The tensor tests whether every input is at most the final label. -/
theorem order_target {N d : ℕ} (x : Fin d → Fin N) (y : Fin N) :
    target (orderTable N) x y = if ∀ i, x i ≤ y then 1 else 0 := by
  simp [target, orderTable]

end Discovery.Binary
