import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Discrete multitape machine with one head per tape -/
namespace TensorLimits.Machine

variable {I Q Γ : Type}

structure Config (I Q Γ : Type) where
  state : Q
  head : I → ℤ
  tape : I → ℤ → Γ

set_option linter.dupNamespace false in
structure Machine (I Q Γ : Type) where
  control : Q → (I → Γ) → Q
  write : Q → (I → Γ) → I → Γ
  move : Q → (I → Γ) → I → ℤ
  bounded : ∀ a b i, -1 ≤ move a b i ∧ move a b i ≤ 1
  answer : Q → Bool

def read (c : Config I Q Γ) : I → Γ := fun i => c.tape i (c.head i)

def step (m : Machine I Q Γ) (c : Config I Q Γ) : Config I Q Γ where
  state := m.control c.state (read c)
  head := fun i => c.head i + m.move c.state (read c) i
  tape := fun i j => if j = c.head i then m.write c.state (read c) i else c.tape i j

def run (m : Machine I Q Γ) : ℕ → Config I Q Γ → Config I Q Γ
  | 0, c => c
  | t+1, c => step m (run m t c)

def signal (m : Machine I Q Γ) (t : ℕ) (c : Config I Q Γ) : Prop :=
  m.answer (run m t c).state = true

end TensorLimits.Machine
