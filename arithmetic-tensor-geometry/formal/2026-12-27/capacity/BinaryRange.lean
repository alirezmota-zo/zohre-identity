import WordSymmetry
import Checksum

/-! Explicit zero-one hash address with its integer carry. -/
namespace Twelve
open Finset
namespace Concrete

variable {Q u v A : ℕ} [NeZero A]

def low (z : Fin (2*Q)) : Fin 2 := ⟨z.val % 2, by omega⟩
def high (z : Fin (2*Q)) : Fin Q := ⟨z.val / 2, by omega⟩
def parity (z : Fin (2*Q)) : Bool := decide (z.val % 2 = 1)

theorem label_low {x y : Fin (2*Q)} (hh : high x = high y) (hl : low x = low y) : x = y := by
  have a := congrArg Fin.val hh
  have b := congrArg Fin.val hl
  dsimp [low, high] at *
  exact Fin.ext (by omega)

theorem label_parity {x y : Fin (2*Q)} (hh : high x = high y)
    (hp : parity x = parity y) : x = y := by
  apply label_low hh
  apply Fin.ext
  simp [parity] at hp
  dsimp [low]
  omega

def raw (h : Coeff v (ZMod A)) (z : Word v) :=
  ∑ i, if z i then (h i).val else 0

theorem raw_le (h : Coeff v (ZMod A)) (z : Word v) : raw h z ≤ v*A := by
  apply (sum_le_sum (s:=univ) (g:=fun _ => A) _).trans_eq (by simp)
  intro i _
  split
  · exact (h i).val_lt.le
  · exact Nat.zero_le _

theorem raw_cast (h : Coeff v (ZMod A)) (z : Word v) :
    (raw h z : ZMod A) = hashWord h z := by
  unfold raw hashWord
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : z i <;> simp [hi]

abbrev Labels (Q u v : ℕ) := Fin (u+v+1) → Fin (2*Q)

def front (x : Labels Q u v) : Fin u → Fin 2 :=
  fun i => low (x (i.castAdd (v+1)))

def tail (x : Labels Q u v) : Word (v+1) :=
  fun i => parity (x (i.natAdd u))

def digits (x : Labels Q u v) : Fin (u+v+1) → Fin Q :=
  fun i => high (x i)

def binary (h : Coeff (v+1) (ZMod A)) (x : Labels Q u v) :=
  A * radix (front x) + raw h (tail x)

def span₂ (u A : ℕ) := 2 * A * 2^u

theorem span₂_pos (u A : ℕ) [NeZero A] : 0 < span₂ u A := by
  have := NeZero.pos A
  unfold span₂
  positivity

theorem binary_lt (hv : v+1 ≤ 2^u) (h : Coeff (v+1) (ZMod A)) (x : Labels Q u v) :
    binary h x < span₂ u A := by
  have h₁ := Nat.mul_lt_mul_of_pos_left (radix_lt (front x)) (NeZero.pos A)
  have h₂ := (raw_le h (tail x)).trans (Nat.mul_le_mul_right A hv)
  rw [Nat.mul_comm (2^u)] at h₂
  unfold binary span₂
  rw [Nat.mul_assoc]
  omega

theorem binary_cast (h : Coeff (v+1) (ZMod A)) (x : Labels Q u v) :
    (binary h x : ZMod A) = hashWord h (tail x) := by
  unfold binary
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, raw_cast]

theorem binary_inj (h : Coeff (v+1) (ZMod A)) (x y : Labels Q u v)
    (e : binary h x = binary h y) (ed : digits x = digits y) (et : tail x = tail y) :
    x = y := by
  unfold binary at e
  rw [et] at e
  have ef := radix_injective (Nat.mul_left_cancel (NeZero.pos A) (Nat.add_right_cancel e))
  funext i
  refine Fin.addCases (m:=u) (n:=v+1) ?_ ?_ i
  · intro j
    exact label_low (congrFun ed _) (congrFun ef j)
  · intro j
    exact label_parity (congrFun ed _) (congrFun et j)

#print axioms label_low
#print axioms label_parity
#print axioms raw_le
#print axioms raw_cast
#print axioms span₂_pos
#print axioms binary_lt
#print axioms binary_cast
#print axioms binary_inj
end Concrete
end Twelve
