import Geometry.ChainBase
import Geometry.WalshDecodeProduct

/-! # Integer numerator with a single shared squaring chain -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {a q J : ℕ}

def chainTerm (G g H d : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ)
    (j : Col a J) (x : Bits (a+q)) : ℤ :=
  ordinary G d j.2 (leftBits x) * tower g H U v j.1.val (rightBits x)

def chainExpression (G g H d : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ)
    (c : Col a J → ℤ) (x : Bits (a+q)) : ℤ :=
  ∑ j, chainTerm G g H d U v j x * c j

end TensorLimits.WalshDecode
