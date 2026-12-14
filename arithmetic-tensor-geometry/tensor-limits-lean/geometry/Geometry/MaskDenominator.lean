import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-! A common positive denominator for finitely many masked rational
approximants. The scaled errors satisfy the same relative tolerance. -/
namespace TensorLimits.MaskDenominator
open Finset

theorem clear {X I : Type} [Fintype X] [Fintype I] (b : X → I → ℤ) (u : X → I → ℚ)
    (he : ∀ x i, |u x i - (b x i : ℚ)| ≤ 1/8) :
    ∃ (Q : ℕ) (v e : X → I → ℤ), 0 < Q ∧ (∀ x i, (v x i:ℚ) = (Q:ℚ) * u x i) ∧
    (∀ x i, v x i = (Q:ℤ) * b x i + e x i) ∧ ∀ x i, 8*|e x i| ≤ (Q:ℤ) := by
  let Q := ∏ x, ∏ i, (u x i).den
  have hQ : 0 < Q := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun x _ =>
    prod_ne_zero_iff.mpr fun i _ => (u x i).den_nz)
  have hv (x : X) (i : I) : ∃ m : ℤ, (m:ℚ) = (Q:ℚ) * u x i := by
    have hd : (u x i).den ∣ Q :=
      dvd_trans (dvd_prod_of_mem (fun j => (u x j).den) (mem_univ i))
        (dvd_prod_of_mem (fun y => ∏ j, (u y j).den) (mem_univ x))
    obtain ⟨k,hk⟩ := hd
    have hnum := (div_eq_iff (Nat.cast_ne_zero.mpr (u x i).den_nz)).mp (Rat.num_div_den (u x i))
    refine ⟨(u x i).num * k,?_⟩
    rw [hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,hnum,mul_assoc,mul_comm (u x i)]
  choose v hv using hv
  let e := fun x i => v x i - (Q:ℤ) * b x i
  refine ⟨Q,v,e,hQ,hv,fun x i => (add_sub_cancel _ _).symm,?_⟩
  intro x i
  have ha : (e x i : ℚ) = (Q:ℚ) * (u x i - b x i) := by
    simp only [e,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hv,mul_sub]
  have hb : 8 * |(e x i:ℚ)| ≤ (Q:ℚ) := by
    have h0 : 0 ≤ (Q:ℚ) := Nat.cast_nonneg Q
    rw [ha,abs_mul,abs_of_nonneg h0,mul_left_comm]
    apply mul_le_of_le_one_right h0
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℚ) < 8)).mp (he x i)
  exact_mod_cast hb

end TensorLimits.MaskDenominator
