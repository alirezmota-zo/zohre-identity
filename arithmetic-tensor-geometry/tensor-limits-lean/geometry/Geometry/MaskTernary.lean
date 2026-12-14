import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Balanced ternary packing for the modular mask argument in Theorem 7.1.
The error is attached to each fixed representative. Once the last words
agree, their entire contributions, including the errors, cancel. -/
namespace TensorLimits.MaskTernary
open Finset

variable {X I : Type} {Q w h : ℕ}

private def pack (a : X → I → ℤ) (x y : Fin h → X) (i : I) : ℤ :=
  ∑ j : Fin h, (3:ℤ)^j.val * (a (x j) i - a (y j) i)

private theorem split_pack (a : X → I → ℤ) (x y : Fin (h+1) → X) (i : I) :
    pack a x y i =
      pack a (fun j : Fin h => x j.castSucc) (fun j => y j.castSucc) i +
        (3:ℤ)^h * (a (x (Fin.last h)) i - a (y (Fin.last h)) i) := by
  unfold pack
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem pack_bound (a : X → I → ℤ)
    (ha : ∀ u v i, 8*|a u i - a v i| ≤ 10*(Q:ℤ))
    (x y : Fin h → X) (i : I) :
    8*|pack a x y i| ≤ 5*(Q:ℤ)*((3:ℤ)^h-1) := by
  induction h with
  | zero => simp [pack]
  | succ h ih =>
    rw [split_pack,pow_succ]
    have hp : 0 ≤ (3:ℤ)^h := by positivity
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide : (0:ℤ) ≤ 8)).trans ?_
    rw [abs_mul,abs_of_nonneg hp]
    have hx := ih (fun j => x j.castSucc) (fun j => y j.castSucc)
    have hy := mul_le_mul_of_nonneg_left (ha (x (Fin.last h)) (y (Fin.last h)) i) hp
    linarith only [hx,hy]

private theorem pack_eq (hQ : 0 < Q) (a : X → I → ℤ)
    (ha : ∀ u v i, 8*|a u i - a v i| ≤ 10*(Q:ℤ))
    (hs : ∀ u v, u ≠ v → ∃ i, 6*(Q:ℤ) ≤ 8*|a u i - a v i|)
    (x y : Fin h → X) (hc : ∀ i, pack a x y i = 0) : x = y := by
  induction h with
  | zero => exact funext (fun j => Fin.elim0 j)
  | succ h ih =>
    let x' := fun j : Fin h => x j.castSucc
    let y' := fun j : Fin h => y j.castSucc
    have hl : x (Fin.last h) = y (Fin.last h) := by
      by_contra hn
      obtain ⟨i,hi⟩ := hs _ _ hn
      have he := hc i
      rw [split_pack] at he
      have hp : 0 ≤ (3:ℤ)^h := by positivity
      have hlower := mul_le_mul_of_nonneg_left hi hp
      have hu := pack_bound a ha x' y' i
      rw [show pack a x' y' i = _ from eq_neg_of_add_eq_zero_left he,
        abs_neg, abs_mul, abs_of_nonneg hp] at hu
      have hq : 0 < (Q:ℤ) := by exact_mod_cast hQ
      linarith only [hu,hlower,hq,mul_nonneg hp hq.le]
    have he : x' = y' := by
      apply ih
      intro i
      have hz := hc i
      rw [split_pack,hl,sub_self,mul_zero,add_zero] at hz
      exact hz
    exact funext (Fin.lastCases hl (fun j => congrFun he j))

/-- Ternary sums of fixed modular representatives separate all ordered lists
of length h as soon as 3^h ≤ w. No assumption on the number of coordinates
or on the subgroup containing the representatives is needed. -/
theorem inject_eighth (hQ : 0 < Q) (hw : 3^h ≤ w) (b : X → I → ℤ)
    (v g e : X → I → ℤ) (hb : ∀ x i, b x i = 0 ∨ b x i = 1)
    (hi : Function.Injective b) (he : ∀ x i, 8*|e x i| ≤ (Q:ℤ))
    (hv : ∀ x i, v x i = (Q:ℤ)*(b x i + w*g x i) + e x i)
    (x y : Fin h → X)
    (hc : ∀ i, (↑(Q*w) : ℤ) ∣ (∑ j : Fin h, (3:ℤ)^j.val * v (x j) i) -
      ∑ j : Fin h, (3:ℤ)^j.val * v (y j) i) : x = y := by
  let a := fun u i => (Q:ℤ)*b u i + e u i
  have hq : 0 < (Q:ℤ) := by exact_mod_cast hQ
  have herr (u : X) (i : I) : -(Q:ℤ) ≤ 8*e u i ∧ 8*e u i ≤ Q := by
    constructor <;> linarith only [he u i,le_abs_self (e u i),neg_le_abs (e u i)]
  have ha (u t : X) (i : I) : 8*|a u i - a t i| ≤ 10*(Q:ℤ) := by
    have hu := herr u i
    have ht := herr t i
    unfold a
    rw [Int.abs_eq_natAbs]
    rcases hb u i with h₁ | h₁ <;> rcases hb t i with h₂ | h₂ <;>
      simp only [h₁,h₂,mul_zero,mul_one] <;> omega
  have hs (u t : X) (hn : u ≠ t) : ∃ i, 6*(Q:ℤ) ≤ 8*|a u i - a t i| := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hi.ne hn)
    refine ⟨i,?_⟩
    have hu := herr u i
    have ht := herr t i
    unfold a
    rw [Int.abs_eq_natAbs]
    rcases hb u i with h₁ | h₁ <;> rcases hb t i with h₂ | h₂ <;>
      simp only [h₁,h₂,mul_zero,mul_one] <;> omega
  apply pack_eq hQ a ha hs x y
  intro i
  have hd : (↑(Q*w) : ℤ) ∣ pack a x y i := by
    have heq :
        (∑ j : Fin h, (3:ℤ)^j.val * v (x j) i) - ∑ j : Fin h, (3:ℤ)^j.val * v (y j) i =
        pack a x y i + (↑(Q*w):ℤ) * pack g x y i := by
      unfold pack
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      unfold a
      rw [hv,hv,Nat.cast_mul]
      ring
    have hdiv := hc i
    rw [heq] at hdiv
    exact (dvd_add_left (dvd_mul_right _ _)).mp hdiv
  have hh : (3:ℤ)^h ≤ (w:ℤ) := by exact_mod_cast hw
  have hu : |pack a x y i| < (↑(Q*w):ℤ) := by
    rw [Nat.cast_mul]
    linarith only [pack_bound a ha x y i,mul_le_mul_of_nonneg_left hh hq.le,hq,
      show (0:ℤ) ≤ (Q:ℤ)*w by positivity]
  rw [Int.abs_eq_natAbs] at hu
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

/-- Specialisation to the accuracy convention of Theorem 7.1. -/
theorem inject (hQ : 0 < Q) (hw : 3^h ≤ w) (b : X → I → ℤ)
    (v g e : X → I → ℤ) (hb : ∀ x i, b x i = 0 ∨ b x i = 1)
    (hi : Function.Injective b) (he : ∀ x i, 256*|e x i| ≤ (Q:ℤ))
    (hv : ∀ x i, v x i = (Q:ℤ)*(b x i + w*g x i) + e x i)
    (x y : Fin h → X)
    (hc : ∀ i, (↑(Q*w) : ℤ) ∣ (∑ j : Fin h, (3:ℤ)^j.val * v (x j) i) -
      ∑ j : Fin h, (3:ℤ)^j.val * v (y j) i) : x = y := by
  apply inject_eighth hQ hw b v g e hb hi _ hv x y hc
  intro u i
  linarith only [he u i,abs_nonneg (e u i)]

end TensorLimits.MaskTernary
