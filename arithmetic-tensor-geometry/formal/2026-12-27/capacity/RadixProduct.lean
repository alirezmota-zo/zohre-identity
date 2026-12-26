import RadixLayers
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination

/-! Exact divisibility and integer error for a single product. -/
namespace Descending
open Finset

variable {I S Z : Type} [Fintype S]

omit [Fintype S] in
theorem product_expansion (A : Finset S) (d : S → ℤ) (w U : ℤ) :
    ∃ v : ℤ, (∏ s ∈ A, (1+w*U*d s)) =
      1 + w*U*(∑ s ∈ A, d s) + w*U^2*v := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert s A hs ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v + w*d s*(∑ t ∈ A, d t) + w*U*d s*v, ?_⟩
    rw [prod_insert hs, sum_insert hs, hv]
    ring

def numerator (x : I → S → Z) (D : S → Z → ℤ) (B w : ℤ) (R a : ℕ) (i : I) : ℤ :=
  B^a * ∏ s, (1+w*B^R*D s (x i s))

theorem integer_error {x : I → S → Z} {D : S → Z → ℤ}
    {B w T : ℤ} {R a k : ℕ} (hb : 1 ≤ B) (ha : a+k+1 = R) (i : I)
    (hf : Fits B w k T (rowSum x D i)) :
    ∃ g : ℤ, B * |B^(2*R)*(T+w*g) - numerator x D B w R a i| ≤ (w+1)*B^(2*R) := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨v,hv⟩ := product_expansion univ (fun s => D s (x i s)) w (B^R)
  refine ⟨g+B^a*v, ?_⟩
  have hp : 0 ≤ B := by omega
  have hexp : B^(2*R) = (B^R)^2 := by rw [mul_comm, pow_mul]
  have hadd : B^a * B^R * B^(k+1) = B^(2*R) := by
    rw [← pow_add, ← pow_add, show a+R+(k+1) = 2*R by omega]
  let e := B^(k+1)*(T+w*g) - w*rowSum x D i
  have he : B^(2*R)*(T+w*(g+B^a*v)) - numerator x D B w R a i =
      B^a * B^R * e - B^a := by
    unfold numerator
    rw [hv]
    unfold e rowSum
    linear_combination (T+w*g) * (-hadd) + w*B^a*v*hexp
  have hmul := mul_nonneg (pow_nonneg hp a) (pow_nonneg hp R)
  have hu : |B^a * B^R * e - B^a| ≤ B^a * B^R * (w*B^k) + B^a := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hmul, abs_of_nonneg (pow_nonneg hp a)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hg hmul) _
  rw [he]
  apply (mul_le_mul_of_nonneg_left hu hp).trans
  have hsmall : B*B^a ≤ B^(2*R) := by
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ hb (by omega)
  rw [pow_succ] at hadd
  linear_combination hsmall + w * hadd

#print axioms product_expansion
#print axioms integer_error
end Descending
