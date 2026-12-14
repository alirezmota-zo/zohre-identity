import TensorLimits.Signatures
import Mathlib.Data.Nat.Choose.Basic

namespace TensorLimits.Signatures
theorem simplex_eq_choose (u d : ℕ) : simplexCard u d = Nat.choose (u+d) u := by
  induction u generalizing d with
  | zero => simp [simplexCard]
  | succ u ih =>
    induction d with
    | zero => simp [simplexCard]
    | succ d inner =>
      rw [simplexCard,ih,inner]
      rw [show u+(d+1) = u+1+d by omega]
      exact (Nat.choose_succ_succ (u+1+d) u).symm

variable {A X I : Type} {f : A → X → Bool} {s : List X} {u : X → I → Rat}
  {p : Int} {is : List I}

/-- The full signature bound for rational functions, in binomial notation. -/
theorem quotient_choose {P Q : A → X → Rat} {cs : List A} {a : Nat}
    (hp : 1 < p) (hi : ∀ i, i ∈ is)
    (hP : ∀ b, Weighted (ordinary is a) is u 1 (P b))
    (hQ : ∀ b, Weighted (ordinary is a) is u 1 (Q b))
    (hn : ∀ b, ∀ x ∈ s, Q b x ≠ 0)
    (h : ∀ b, ∀ x ∈ s, Residue p (P b x / Q b x) (if f b x then 1 else 0))
    (hd : (s.map (word f cs)).Nodup) :
    s.length ≤ Nat.choose (is.length+a*cs.length) is.length := by
  rw [← simplex_eq_choose]
  exact rational_binomial_bound hp hi hP hQ hn h hd
end TensorLimits.Signatures
