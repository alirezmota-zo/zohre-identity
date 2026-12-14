import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

/-! Cut expansion for actual finite wire networks and the simultaneous-cut theorem.
No assumption about continuity, subadditivity or a flattening-rank formula is used.
The arithmetic lower bound on the partition rank of the *sum* is a separate input. -/

namespace Discovery.Wires
open Finset
noncomputable section
open scoped Classical
variable {V E A K : Type} [Fintype V] [Fintype E] [DecidableEq E] [CommSemiring K]

/-- Each edge is a shared summation index. Its two endpoints can use it jointly
with all their other incident indices. Dimension one encodes an unused edge. -/
structure Network (V E A K : Type) (src dst : E → V) where
  dim : E → ℕ
  pos : ∀ e, 0 < dim e
  table : V → ((e : E) → Fin (dim e)) → A → K
  locality : ∀ v i j, (∀ e, src e = v ∨ dst e = v → i e = j e) → table v i = table v j

variable {src dst : E → V}
abbrev Side (V : Type) := V → Bool
def Proper (s : Side V) := (∃ v, s v = true) ∧ (∃ v, s v = false)
def Cross (src dst : E → V) (s : Side V) (e : E) := s (src e) ≠ s (dst e)

def tensor (w : Network V E A K src dst) (x : V → A) : K :=
  ∑ i : (e : E) → Fin (w.dim e), ∏ v : V, w.table v i (x v)

def cutSize (w : Network V E A K src dst) (s : Side V) : ℕ :=
  ∏ e : {e // Cross src dst s e}, w.dim e.val

/-- A function factors through the coordinates on one side. -/
def Uses (s : Side V) (b : Bool) (f : (V → A) → K) : Prop :=
  ∀ x y, (∀ v, s v = b → x v = y v) → f x = f y

/-- This form of partition rank quantifies over all finite product decompositions.
Every summand may split the sites differently. -/
def RankLower (Z : (V → A) → K) (num den : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (s : I → Side V) (l r : I → (V → A) → K),
    (∀ i, Proper (s i)) → (∀ i, Uses (s i) true (l i)) →
    (∀ i, Uses (s i) false (r i)) →
    (∀ x, Z x = ∑ i, l i x * r i x) → num ≤ den * Fintype.card I

section Split
variable (w : Network V E A K src dst) (s : Side V)
abbrev Outer := (e : {e // Cross src dst s e}) → Fin (w.dim e.val)
abbrev Inner := {e : E // ¬ Cross src dst s e}
abbrev WLeft := (e : {e : Inner (src := src) (dst := dst) s // s (src e.val) = true}) →
    Fin (w.dim e.val.val)
abbrev WRight := (e : {e : Inner (src := src) (dst := dst) s // ¬ s (src e.val) = true}) →
    Fin (w.dim e.val.val)

def splitEdge : ((e : E) → Fin (w.dim e)) ≃ Outer w s × WLeft w s × WRight w s :=
  (Equiv.piEquivPiSubtypeProd (Cross src dst s) (fun e => Fin (w.dim e))).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piEquivPiSubtypeProd
      (fun e : Inner (src := src) (dst := dst) s => s (src e.val) = true)
      (fun e => Fin (w.dim e.val))))

def emptyL : WLeft w s := fun _ => ⟨0,w.pos _⟩
def emptyR : WRight w s := fun _ => ⟨0,w.pos _⟩

def lm (c : Outer w s) (l : WLeft w s) (x : V → A) : K :=
  ∏ v : {v // s v = true}, w.table v.val ((splitEdge w s).symm (c,l,emptyR w s)) (x v)
def rm (c : Outer w s) (r : WRight w s) (x : V → A) : K :=
  ∏ v : {v // ¬ s v = true}, w.table v.val ((splitEdge w s).symm (c,emptyL w s,r)) (x v)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem internal_side (e : E) (v : V) (inc : src e = v ∨ dst e = v)
    (same : ¬ Cross src dst s e) : s (src e) = s v := by
  unfold Cross at same
  rcases inc with h | h
  · rw [h]
  · rw [← h]
    exact not_not.mp same

omit [Fintype E] [DecidableEq E] in
theorem factor (c : Outer w s) (l : WLeft w s) (r : WRight w s) (x : V → A) :
    (∏ v, w.table v ((splitEdge w s).symm (c,l,r)) (x v)) = lm w s c l x * rm w s c r x := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => s v = true)]
  unfold lm rm
  congr 1
  · apply Fintype.prod_congr
    intro v
    refine congrFun (w.locality v.val _ _ ?_) (x v)
    intro e he
    by_cases hc : Cross src dst s e
    · simp [splitEdge,hc]
    · have hv : s (src e) = true := (internal_side s e v he hc).trans v.property
      simp [splitEdge, hc, hv]
  · apply Fintype.prod_congr
    intro v
    refine congrFun (w.locality v.val _ _ ?_) (x v)
    intro e he
    by_cases hc : Cross src dst s e
    · simp [splitEdge,hc]
    · have hv : ¬s (src e) = true := fun h =>
        v.property ((internal_side s e v he hc).symm.trans h)
      simp [splitEdge, hc, hv]

def left (c : Outer w s) (x : V → A) := ∑ l, lm w s c l x
def right (c : Outer w s) (x : V → A) := ∑ r, rm w s c r x

theorem left_uses (c : Outer w s) : Uses s true (left w s c) := by
  intro x y he
  unfold left lm
  apply Fintype.sum_congr
  intro l
  apply Fintype.prod_congr
  intro v
  rw [he v v.property]

theorem right_uses (c : Outer w s) : Uses s false (right w s c) := by
  intro x y he
  unfold right rm
  apply Fintype.sum_congr
  intro r
  apply Fintype.prod_congr
  intro v
  rw [he v (by simpa using v.property)]

theorem expand (x : V → A) :
    tensor w x = ∑ c : Outer w s, left w s c x * right w s c x := by
  unfold tensor
  rw [← Equiv.sum_comp (splitEdge w s).symm, Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro c
  rw [Fintype.sum_prod_type]
  unfold left right
  rw [Finset.sum_mul]
  apply Fintype.sum_congr
  intro l
  rw [Finset.mul_sum]
  exact Fintype.sum_congr _ _ (fun r => factor w s c l r x)

omit [Fintype V] [CommSemiring K] in
theorem size_eq : Fintype.card (Outer w s) = cutSize w s := by
  unfold Outer cutSize
  rw [Fintype.card_pi]
  simp

end Split

/-- A single physical summand works simultaneously for every proper partition.
The conclusion is in dimensions, so there is no floating-point logarithm. -/
theorem one_network {J : Type} [Fintype J] [Nonempty J]
    (ws : J → Network V E A K src dst) {num den : ℕ}
    (lower : RankLower (fun x => ∑ j, tensor (ws j) x) num den) :
    ∃ j, ∀ s : Side V, Proper s →
      num ≤ den * Fintype.card J * cutSize (ws j) s := by
  by_contra neg
  push Not at neg
  choose s proper small using neg
  let I := (j : J) × Outer (ws j) (s j)
  have total := lower I (fun p => s p.1)
      (fun p => left (ws p.1) (s p.1) p.2) (fun p => right (ws p.1) (s p.1) p.2)
      (fun p => proper p.1) (fun p => left_uses _ _ _) (fun p => right_uses _ _ _) (by
        intro x
        unfold I
        rw [Fintype.sum_sigma]
        exact Fintype.sum_congr _ _ fun j => expand (ws j) (s j) x)
  have total' : num ≤ den * ∑ j, cutSize (ws j) (s j) := by
    simpa only [I, Fintype.card_sigma, size_eq] using total
  have lt : (∑ j, den * Fintype.card J * cutSize (ws j) (s j)) < ∑ _ : J, num :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty (fun j _ => small j)
  rw [← Finset.mul_sum, Finset.sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at lt
  have bad := Nat.mul_le_mul_left (Fintype.card J) total'
  rw [mul_left_comm (Fintype.card J) den, ← mul_assoc] at bad
  exact (not_lt_of_ge bad) lt

end
end Discovery.Wires
