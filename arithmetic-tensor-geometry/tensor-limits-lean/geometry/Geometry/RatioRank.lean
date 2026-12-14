import Geometry.RatioSupport
import TensorLimits.LocalRatios
import TensorLimits.Depth
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Rat

/-!
The separating functions of Lemma 7.2 are independent over the rationals.
Each evaluation point has its own denominator, common to all the functions.
Divide a putative relation by a coefficient of smallest local valuation.
At its own evaluation point the normalized relation reduces to one.
-/
namespace TensorLimits.RatioRank
open TensorLimits.LocalRatios TensorLimits.Depth Finset

variable {X I : Type} {p : ℤ}

/-- Choose a nonzero coefficient by which all coefficients can be divided
inside the local ring. The initial nonzero index may lie outside the set. -/
theorem pivot (hp : LocalRatios.Prime p) (a : X → ℚ) {i : X} (hi : a i ≠ 0)
    (S : Finset X) : ∃ y, a y ≠ 0 ∧ ∀ x ∈ S, Integral p (a x / a y) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨i,hi,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨y,hy,hr⟩ := ih
    rcases integral_or_inverse hp (a j / a y) with h | ⟨t,ht,he⟩
    · exact ⟨y,hy,by simpa only [forall_mem_insert] using And.intro h hr⟩
    · have hj : a j ≠ 0 := by
        intro hz
        simp [hz] at he
      have h : Integral p (a y / a j) := by
        have heq : a y / a j = (p : ℚ) * t := by
          apply mul_left_cancel₀ (div_ne_zero hj hy)
          rw [div_mul_div_cancel₀ hy,div_self hj,he]
        rw [heq]
        exact (Integral.int hp _).mul hp ht
      refine ⟨j,hj,?_⟩
      rw [forall_mem_insert]
      constructor
      · rw [div_self hj]
        exact Integral.one hp
      · intro x hx
        rw [← div_mul_div_cancel₀ (a := a x) (c := a j) hy]
        exact (hr x hx).mul hp h

theorem sum_cong (hp : LocalRatios.Prime p) (S : Finset X)
    {f g : X → ℚ} (h : ∀ x, Cong p 1 (f x) (g x)) :
    Cong p 1 (∑ x ∈ S, f x) (∑ x ∈ S, g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Cong.refl hp 1 0
  | @insert j S hj ih =>
    obtain ⟨t,ht,he⟩ := h j
    obtain ⟨u,hu,hf⟩ := ih
    refine ⟨t+u,ht.add hp hu,?_⟩
    rw [sum_insert hj,sum_insert hj,add_sub_add_comm,he,hf,mul_add]

theorem independent [Fintype X] [DecidableEq X] (hp : LocalRatios.Prime p)
    (v : X → X → ℚ)
    (hm : ∀ y, ∃ c : ℚ, c ≠ 0 ∧ ∀ x, Cong p 1 (v x y / c) (if x = y then 1 else 0)) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hi
  obtain ⟨y,hy,hr⟩ := pivot hp a hi univ
  obtain ⟨c,_,hc⟩ := hm y
  have hz : ∑ x, a x * v x y = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun ha y
  have he : ∑ x, (v x y / c) * (a x / a y) = 0 := by
    simp_rw [div_mul_div_comm,mul_comm (v _ y)]
    rw [← Finset.sum_div,hz,zero_div]
  have h := sum_cong hp univ (fun x => (hc x).scale hp (hr x (mem_univ x)))
  rw [he] at h
  have h' : Cong p 1 0 1 := by
    simpa [ite_mul, div_self hy] using h
  exact Cong.not_zero_one p h'.symm

/-- Degree bound for a family of common-denominator residue indicators.
The local congruence already suffices for independence. The extra integrality
and nonvanishing conditions expose the quotient representation. -/
theorem card_bound [Fintype X] [Fintype I] [DecidableEq X] {p d : ℕ}
    (hp : LocalRatios.Prime (p : ℤ)) (f : X → Poly I) (z : X → I → ℚ)
    (hd : ∀ x, (f x).wdeg (fun _ => 1) ≤ d)
    (hm : ∀ y, ∃ c : ℚ, c ≠ 0 ∧ ∀ x, Integral (p : ℤ) ((f x).eval (z y) / c) ∧
      Cong (p : ℤ) 1 ((f x).eval (z y) / c) (if x = y then 1 else 0)) :
    Fintype.card X ≤ (d + 1) ^ Fintype.card I := by
  apply RatioSupport.card_le f hd z
  apply independent hp
  intro y
  obtain ⟨c,hc,hr⟩ := hm y
  exact ⟨c,hc,fun x => (hr x).2⟩

end TensorLimits.RatioRank
