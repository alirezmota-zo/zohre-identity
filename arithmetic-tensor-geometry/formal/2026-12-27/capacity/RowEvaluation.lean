import WordSymmetry
import Mathlib.Algebra.BigOperators.Fin

/-!
# Evaluation of augmented rows
Formal development assisted by Astra (OpenAI Codex).
-/
noncomputable section
namespace Twelve
open Finset
variable {J : Type} [Fintype J] {v A : ℕ}

def IndependentRows (X : J → Fin (v+1) → ℕ) : Prop :=
  ∀ c : J → ZMod 2, (∀ i, ∑ j, c j * (X j i : ZMod 2) = 0) → ∀ j, c j = 0

def rowEval (x : Fin (v+1) → ℕ) (p : Coeff v (ZMod A) × ZMod A) : ZMod A :=
  ∑ i, (x i : ZMod A) * (Fin.cons (α := fun _ => ZMod A) (-p.2) p.1 i)

end Twelve
end
