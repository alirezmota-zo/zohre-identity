import Geometry.ChainRows
import Geometry.WalshDecodeReading

/-! # Descending decoder with height-dependent shifts

The denominator is common to all columns. The shift at a given group
depends on the height of that column in the shared chain.
-/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {q a J : ℕ}

lemma chain_discount (h P g : ℕ) (hg : (h+1)*J+P ≤ g) (j : Fin J) (q t : ℕ) :
    (h+1)*cScore j.val (t % (q+1)) ≤ g*t := by
  calc
    _ ≤ (h+1)*(J*t) := Nat.mul_le_mul_left _ ((cScore_le _ _).trans
      (Nat.mul_le_mul j.isLt.le (Nat.mod_le _ _)))
    _ ≤ g*t := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

def chainSystem (u : Fin q → ℤ) (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (h P g : ℕ) (hg : (h+1)*J+P ≤ g) (F R : Bits (a+q) → Col a J → ℤ) :
    System (Bits (a+q)) (Col a J) where
  cols := univ.toList
  group := cGroup u
  A := fun t j => g*t - (h+1)*cScore j.1.val (t % (q+1))
  V := fun x j => F x j + 2^(h+1)*R x j
  B := (q+1)*2^(a+1)
  b := g*((q+1)*2^(a+1))
  P := P
  h := h
  inside := cGroup_lt hu hs
  room := le_trans (by omega : P ≤ g) (Nat.le_mul_of_pos_right _ (by positivity))
  fits := by
    intro t ht j
    have hmul := Nat.mul_le_mul_left g (show t+1 ≤ (q+1)*2^(a+1) from ht)
    rw [Nat.mul_succ] at hmul
    omega
  gap := by
    intro t _ j
    have hx := chain_discount h P g hg j.1 q t
    have hy := Nat.mul_le_mul_left (h+1) (chain_step j.1.val q t)
    have hz := Nat.mul_le_mul_left (h+1) j.1.isLt.le
    rw [Nat.mul_add] at hy
    rw [Nat.mul_succ]
    omega

lemma chainSystem_congruent (u : Fin q → ℤ) (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (h P g : ℕ) (hg : (h+1)*J+P ≤ g) (F R : Bits (a+q) → Col a J → ℤ) :
    (chainSystem u hu hs h P g hg F R).Congruent F :=
  fun x j => ⟨R x j,rfl⟩

lemma chainSystem_coeff (u : Fin q → ℤ) (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (h P g : ℕ) (hg : (h+1)*J+P ≤ g) (F R : Bits (a+q) → Col a J → ℤ)
    {G d : ℕ} {U : Fin q → ℕ} {v : ℕ → Fin q → ℤ}
    (he : ∀ x j, Bits.transform (chainTerm G g (h+1) d U v j) x =
        2^(g*cGroup u x - (h+1)*cScore j.1.val (cGroup u x % (q+1)))*(F x j + 2^(h+1)*R x j))
    (c : Col a J → ℤ) :
    (chainSystem u hu hs h P g hg F R).coeff c = Bits.transform (chainExpression G g (h+1) d U v c) := by
  ext x
  unfold System.coeff chainExpression
  simp only [chainSystem]
  rw [total_univ,transform_linear c (chainTerm G g (h+1) d U v)]
  simp_rw [he]

lemma chainSystem_coeff' (u : Fin q → ℤ) (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (h P g : ℕ) (hg : (h+1)*J+P ≤ g) (F R : Bits (a+q) → Col a J → ℤ)
    {G d : ℕ} {U : Fin q → ℕ} {v : ℕ → Fin q → ℤ}
    (he : ∀ x j, 2^((h+1)*cScore j.1.val (cGroup u x % (q+1))) *
        Bits.transform (chainTerm G g (h+1) d U v j) x =
        2^(g*cGroup u x)*(F x j + 2^(h+1)*R x j))
    (c : Col a J → ℤ) :
    (chainSystem u hu hs h P g hg F R).coeff c = Bits.transform (chainExpression G g (h+1) d U v c) := by
  refine chainSystem_coeff u hu hs h P g hg F R (fun x j => ?_) c
  apply mul_left_cancel₀ (show (2:ℤ)^((h+1)*cScore j.1.val (cGroup u x % (q+1))) ≠ 0 by positivity)
  rw [he,←mul_assoc,←pow_add,Nat.add_sub_of_le (chain_discount h P g hg j.1 q _)]

end TensorLimits.WalshDecode
