import FiniteCover
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Dependence in a residue class and the binary sign-flip symmetry. -/
noncomputable section
namespace Twelve
open Finset
abbrev Word (v : ℕ) := Fin v → Bool
abbrev Coeff (v : ℕ) (G : Type) := Fin v → G
variable {v : ℕ} {G : Type} [AddCommGroup G]

def hashWord (h : Coeff v G) (z : Word v) : G :=
  ∑ i, if z i then h i else 0

def flipWord (u : Word v) (z : Word v) : Word v :=
  fun i => if u i then !(z i) else z i

def signs (u : Word v) (h : Coeff v G) : Coeff v G :=
  fun i => if u i then -h i else h i

@[simp] theorem flip_twice (u z : Word v) : flipWord u (flipWord u z) = z := by
  funext i
  by_cases h : u i <;> simp [flipWord,h]

@[simp] theorem signs_twice (u : Word v) (h : Coeff v G) : signs u (signs u h) = h := by
  funext i
  by_cases hi : u i <;> simp [signs,hi]

def flipPerm (u : Word v) : Equiv.Perm (Word v) :=
  ⟨flipWord u, flipWord u, flip_twice u, flip_twice u⟩

def signPerm (u : Word v) : Equiv.Perm (Coeff v G) :=
  ⟨signs u, signs u, signs_twice u, signs_twice u⟩

theorem shift_hash (u z : Word v) (h : Coeff v G) :
    hashWord (signs u h) (flipWord u z) = hashWord h z - hashWord h u := by
  unfold hashWord
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    by_cases hi : u i <;> by_cases hz : z i <;> simp [flipWord, signs, hi, hz]

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- An explicitly nontrivial binary linear dependency of augmented rows
(1,z). The class is specified by the word z whose failure is tested. -/
def Dependent (h : Coeff v G) (g : G) : Prop :=
  ∃ c : Word v → ZMod 2, c ≠ 0 ∧ (∀ z, c z ≠ 0 → hashWord h z = g) ∧
    (∑ z, c z) = 0 ∧ ∀ i, ∑ z, c z * bit (z i) = 0

def bad (h : Coeff v G) (g : G) : Bool := by
  classical
  exact decide (Dependent h g)

theorem dep_flip (u z : Word v) (h : Coeff v G)
    (hd : Dependent h (hashWord h z)) :
    Dependent (signs u h) (hashWord (signs u h) (flipWord u z)) := by
  obtain ⟨c,hn,hs,h0,hbit⟩ := hd
  let d := fun y => c (flipWord u y)
  have hd' (y) : d (flipWord u y) = c y := by simp [d]
  refine ⟨d,?_,?_,?_,?_⟩
  · intro he
    apply hn
    funext y
    rw [← hd', he]
    rfl
  · intro y hy
    have h' := hs (flipWord u y) hy
    rw [← flip_twice u y, shift_hash, h', shift_hash]
  · rw [← Equiv.sum_comp (flipPerm u) d]
    simpa only [flipPerm, Equiv.coe_fn_mk, hd'] using h0
  · intro i
    rw [← Equiv.sum_comp (flipPerm u) (fun y => d y * bit (y i))]
    change (∑ y, d (flipWord u y) * bit (flipWord u y i)) = 0
    simp only [hd']
    by_cases hi : u i
    · have hflip (y : Word v) : bit (flipWord u y i) = 1 - bit (y i) := by
        by_cases h' : y i <;> simp [flipWord,bit,hi,h']
      simp only [hflip, mul_sub, mul_one, sum_sub_distrib, h0, hbit, sub_self]
    · simpa only [flipWord, hi, Bool.false_eq_true, ite_false] using hbit i

theorem bad_flip (u z : Word v) (h : Coeff v G) :
    bad (signs u h) (hashWord (signs u h) (flipWord u z)) =
      bad h (hashWord h z) := by
  classical
  have he : Dependent (signs u h) (hashWord (signs u h) (flipWord u z)) ↔
      Dependent h (hashWord h z) := by
    refine ⟨fun hp => ?_, dep_flip u z h⟩
    simpa using dep_flip u (flipWord u z) (signs u h) hp
  simp [bad,he]

theorem word_uniform [Fintype G] (z y : Word v) :
    (∑ h : Coeff v G, ind (bad h (hashWord h z))) =
     ∑ h : Coeff v G, ind (bad h (hashWord h y)) := by
  let u := fun i => xor (z i) (y i)
  have hu : flipWord u z = y := by
    funext i
    simp only [flipWord,u]
    by_cases hz : z i <;> by_cases hy : y i <;> simp [hz,hy]
  rw [← hu, ← Equiv.sum_comp (signPerm u : Equiv.Perm (Coeff v G))
    (fun h => ind (bad h (hashWord h (flipWord u z))))]
  exact sum_congr rfl fun h _ => congrArg ind (bad_flip u z h).symm

#print axioms flip_twice
#print axioms signs_twice
#print axioms shift_hash
#print axioms dep_flip
#print axioms bad_flip
#print axioms word_uniform
end Twelve
end
