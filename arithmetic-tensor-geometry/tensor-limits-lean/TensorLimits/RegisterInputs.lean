import TensorLimits.RegisterCode

namespace TensorLimits.Registers
open TensorLimits.Construction TensorLimits.Division

variable {n : Nat} {B : Bank}

def decode (n x : Nat) (i : Fin n) : Bool := x.testBit i.val

def name (ha : B.a + B.b = n) (i : Nat) : Option (Fin n) :=
  if h : i%8 = 4 ∧ i/8 < B.a then some ⟨i/8 + B.b, by omega⟩ else
  if h : i%8 = 6 ∧ i/8 < B.b then some ⟨i/8, by omega⟩ else none

theorem digit_eq (x j : Nat) : (digit x j : Rat) = if x.testBit j then 1 else 0 := by
  simp only [digit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h
    have hz : x / 2^j % 2 = 0 := by omega
    rw [hz]; rfl

theorem name_input (ha : B.a + B.b = n) (x i : Nat) :
    init B x i = match name ha i with
      | none => unmasked B i
      | some j => if decode n x j then 1 else 0 := by
  by_cases hl : i%8 = 4 ∧ i/8 < B.a
  · simp only [name,dif_pos hl,init,if_neg (show i ≠ 0 by omega),if_neg (show i%8 ≠ 2 by omega),if_pos hl]
    rw [digit_eq,row,Nat.testBit_div_two_pow]
    rfl
  by_cases hr : i%8 = 6 ∧ i/8 < B.b
  · simp only [name,dif_neg hl,dif_pos hr,init,if_neg (show i ≠ 0 by omega),if_neg (show i%8 ≠ 2 by omega),if_neg hl,if_pos hr]
    rw [digit_eq,col,Nat.testBit_mod_two_pow,decide_eq_true hr.2,Bool.true_and]
    rfl
  · simp only [name,dif_neg hl,dif_neg hr,init,unmasked,if_neg hl,if_neg hr]

theorem name_open (ha : B.a + B.b = n) (i : Nat) {j : Fin n}
    (he : name ha i = some j) : unmasked B i = 1 := by
  unfold name at he
  split at he
  · rename_i hi
    simp only [unmasked,if_neg (show i ≠ 0 by omega),if_neg (show i%8 ≠ 2 by omega),if_pos hi]
  · rename_i hn
    split at he
    · rename_i hi
      simp only [unmasked,if_neg (show i ≠ 0 by omega),if_neg (show i%8 ≠ 2 by omega),
        if_neg hn,if_pos hi]
    · contradiction

def opCode : Op → Fin 3
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 0

def ref (t : Step) (b : Bool) := if b then t.right else t.left

def wire (ha : B.a+B.b = n) (s i : Nat) : Option (Fin n ⊕ Fin s) :=
  if i%2 = 0 then (name ha i).map Sum.inl else
  if h : i/2 < s then some (.inr ⟨i/2,h⟩) else none

variable {p : List Step}

def ops (p : List Step) (i : Fin p.length) : Step := p[i.val]

def circ (ha : B.a+B.b = n) (p : List Step) (i : Fin p.length) :
    Fin 3 × (Bool → Option (Fin n ⊕ Fin p.length)) :=
  (opCode (ops p i).op,fun b => wire ha p.length (ref (ops p i) b))

def constant (B : Bank) (p : List Step) (i : Fin p.length × Bool) : Rat :=
  unmasked B (ref (ops p i.1) i.2)

theorem all_available (hc : Code p) (i : Fin p.length) (b : Bool) :
    available i.val (ref (ops p i) b) := by
  have he : flow p i.val (ops p i) := flow_all hc i.val i.isLt
  cases b
  · exact he.1
  · exact he.2.1

theorem prev {j i : Nat} (hi : available j i) (h : i%2 ≠ 0) :
    i/2 < j ∧ slot (i/2) = i := by
  unfold available slot at hi
  unfold slot
  omega

end TensorLimits.Registers
