import WordBlocks
import TwelveConclusion

/-! Empty intervals between consecutive suffix blocks and the selected
interpolation theorem applied directly to the block data. -/
noncomputable section
namespace Twelve
open Finset

variable {I S Z Y G : Type} [Fintype I] [Fintype S] [Fintype Z] [DecidableEq Z]
variable [AddCommGroup G] {L R v f : ℕ}

theorem same_block {p t L j : ℕ} (hp : p < L) (lo : p+2*L*t ≤ j)
    (hi : j ≤ p+2*L*t+L) : j / (2*L) = t := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm t]
    omega
  · rw [Nat.succ_mul, Nat.mul_comm t]
    omega

/-- Data before selection of good residues. Within a suffix fibre the
prefix and high-digit conditions are expressed by separation and
injectivity. Neither a rank certificate nor a cover is part of this input. -/
structure BlockData (Y : Type) (x : I → S → Z) (C : Finset S)
    (word : I → Word v) (h : Coeff v G) (L R : ℕ) where
  A : S → Z → ℤ
  p : I → ℕ
  q : I → ℕ
  residue : ℕ → G
  group : I → Y
  plo : ∀ i, p i < L
  qlo : ∀ i, q i < R
  add : ∀ i, ∑ s, A s (x i s) = ((p i + 2*L*q i : ℕ) : ℤ)
  hash : ∀ i, hashWord h (word i) = residue (q i)
  separate : ∀ i j, q i = q j → ∀ s : C, x i s.val = x j s.val → group i = group j
  inject : ∀ i j, p i = p j → q i = q j → group i = group j → word i = word j → i = j

variable {x : I → S → Z} {C : Finset S} [Nonempty C] {word : I → Word v}
  {h : Coeff v G}

def BlockData.address (D : BlockData Y x C word h L R)
    (size : (C.card:ℤ) ≤ ((2:ℤ)^f)^L)
    (decode : ∀ t, ∃ (s : C) (u : Z → ZMod 2), ∀ i, bit (word i t) = u (x i s.val)) :
    Address x (2*L*R) f where
  A := D.A
  C := C
  a := fun i => D.p i + 2*L*D.q i
  marked := fun n => bad h (D.residue (n / (2*L))) = false
  add := D.add
  range := by
    intro i
    have h₁ := D.plo i
    have h₂ := Nat.mul_le_mul_left (2*L) (D.qlo i)
    rw [Nat.mul_succ] at h₂
    omega
  rank := by
    intro n _ hn
    have hq (i) (hi : D.p i + 2*L*D.q i = n) : n/(2*L) = D.q i :=
      same_block (D.plo i) hi.le (by omega)
    refine block_rank _ _ n h _ hn word D.group ?_ decode ?_ ?_
    · intro i hi
      rw [D.hash, hq i hi]
    · intro i j hi hj
      exact D.separate i j ((hq i hi).symm.trans (hq j hj))
    · intro i j hi hj
      have e := (hq i hi).symm.trans (hq j hj)
      rw [e] at hi
      exact D.inject i j (Nat.add_right_cancel (hi.trans hj.symm)) e
  gap := by
    intro i hi
    refine ⟨L,size,?_⟩
    intro j hlt _ hj
    by_contra! he
    apply hi
    rw [same_block (D.plo i) hlt.le he] at hj
    rw [same_block (D.plo i) le_rfl (Nat.le_add_right _ L)]
    exact hj

theorem BlockData.hits (D : BlockData Y x C word h L R)
    (size : (C.card:ℤ) ≤ ((2:ℤ)^f)^L)
    (decode : ∀ t, ∃ (s : C) (u : Z → ZMod 2), ∀ i, bit (word i t) = u (x i s.val))
    (i : I) (good : bad h (hashWord h (word i)) = false) :
    (D.address size decode).hits i := by
  change bad h (D.residue ((D.p i + 2*L*D.q i)/(2*L))) = false
  rw [same_block (D.plo i) le_rfl (Nat.le_add_right _ L), ← D.hash]
  exact good

theorem block_budget [Fintype G] [DecidableEq G] [Nonempty S]
    {w : ℤ} {K r : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) {k P : ℕ}
    (hk : 0 < k) (hrange : k*(2*L*R) ≤ 2048*P)
    (hv : 512 ≤ v) (hr : 32 ≤ r)
    (card : (Fintype.card (Word v):ℝ) = Fintype.card G * r)
    (mass : (∑ p : Coeff v G × G, ind (bad p.1 p.2)) ≤
      (Fintype.card (Coeff v G):ℝ) * Fintype.card G * Real.exp (-(v:ℝ)/8))
    (size : (C.card:ℤ) ≤ ((2:ℤ)^bits w K)^L)
    (decode : ∀ t, ∃ (s : C) (u : Z → ZMod 2), ∀ i, bit (word i t) = u (x i s.val))
    (D : ∀ h : Coeff v G, BlockData Y x C word h L R) :
    ∃ h : Fin 12 → Coeff v G,
      (∀ i, ∃ l, ((D (h l)).address size decode).hits i) ∧
      ∃ b : ℕ, (b:ℝ) ≤ 12288 * scale w K * P / k ∧
        ∀ T : I → ℤ, Reads x w K b T :=
  twelve_cover_budget hw hK hk hrange hv hr card mass word
    (fun t => (D t).address size decode) (fun t => (D t).hits size decode)

#print axioms same_block
#print axioms BlockData.address
#print axioms BlockData.hits
#print axioms block_budget
end Twelve
end
