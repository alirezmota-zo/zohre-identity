import CircuitCount
import WitnessRows
import ModularRows

/-!
# Exact local circuit bounds for moduli that are powers of two

Ali Reza Motavalli, Independent researcher
For Zohre

A fixed ordered tuple can occur in a circuit witness only when all its
row evaluations vanish. Away from the counted exceptional tuples the
extra carry row is independent too and has at most two possible values.
Formal development assisted by Astra (OpenAI Codex).
-/
noncomputable section
namespace Twelve
open Finset

variable {v t A a : ℕ}

theorem double_zero [NeZero A] (x : ZMod A) (hx : 2*x = 0) :
    x = 0 ∨ x = ((A/2 : ℕ) : ZMod A) := by
  have h : A ∣ 2*x.val := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hx)
  obtain ⟨m,hm⟩ := h
  have hl := x.val_lt
  have hu : m ≤ 1 := by
    by_contra! hn
    have hb := Nat.mul_le_mul_left A (show 2 ≤ m by omega)
    omega
  rcases (show m = 0 ∨ m = 1 by omega) with h0 | h1
  · left
    have he : x.val = 0 := by rw [h0,mul_zero] at hm; omega
    rw [← ZMod.natCast_zmod_val x,he,Nat.cast_zero]
  · right
    have he : x.val = A/2 := by rw [h1,mul_one] at hm; omega
    rw [← ZMod.natCast_zmod_val x,he]

theorem witness_le_one {G : Type} [AddCommGroup G]
    (Z : Fin v → Word t) (p : Coeff v G × G) : witness Z p ≤ 1 := by
  unfold witness
  split <;> norm_num

theorem dyadic_all (Z : Fin v → Word t) :
    (Fintype.card (ZMod (2^a)):ℝ)^t *
      (∑ p : Coeff v (ZMod (2^a)) × ZMod (2^a), witness Z p) ≤ pairCount v (ZMod (2^a)) := by
  by_cases h : ∃ p : Coeff v (ZMod (2^a)) × ZMod (2^a), witness Z p ≠ 0
  · obtain ⟨q,hq⟩ := h
    let f := fun p : Coeff v (ZMod (2^a)) × ZMod (2^a) =>
      if (fun i => rowEval (rows Z i) p) = 0 then (1:ℝ) else 0
    have he (p) : witness Z p ≤ f p := by
      unfold f
      split
      · exact witness_le_one _ _
      · rename_i hn
        exact (show witness Z p = 0 by
          by_contra hw
          exact hn (funext (witness_eval hw))).le
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun p _ => he p)) (by positivity)).trans_eq ?_
    simpa only [Fintype.card_fin] using
      (witness_independent hq).uniform (0 : Fin t → ZMod (2^a))
  · push Not at h
    simp only [h,sum_const_zero,mul_zero]
    unfold pairCount
    positivity

def axis (t : ℕ) (x : ZMod A) : Option (Fin t) → ZMod A
  | none => x
  | some _ => 0

def solution (Z : Fin v → Word t) (x : ZMod A) (p : Coeff v (ZMod A) × ZMod A) : ℝ :=
  if (fun i => rowEval (extended Z i) p) = axis t x then 1 else 0

theorem witness_solution [NeZero A] (Z : Fin v → Word t) (p : Coeff v (ZMod A) × ZMod A) :
    witness Z p ≤ solution Z 0 p + solution Z ((A/2:ℕ) : ZMod A) p := by
  have hn (x) : 0 ≤ solution Z x p := by unfold solution; split <;> norm_num
  by_cases hw : witness Z p = 0
  · rw [hw]
    exact add_nonneg (hn _) (hn _)
  have he (x) (h : rowEval (carry Z) p = x) : solution Z x p = 1 := by
    unfold solution
    apply if_pos
    funext j
    cases j with
    | none => exact h
    | some i => exact witness_eval hw i
  apply (witness_le_one _ _).trans
  rcases double_zero _ (witness_carry hw) with hh | hh
  · rw [he _ hh]
    exact le_add_of_nonneg_right (hn _)
  · rw [he _ hh]
    exact le_add_of_nonneg_left (hn _)

theorem dyadic_ordinary (Z : Fin v → Word t) (hex : columnException Z = 0) :
    (Fintype.card (ZMod (2^a)):ℝ)^t *
      (∑ p : Coeff v (ZMod (2^a)) × ZMod (2^a), witness Z p) ≤
      pairCount v (ZMod (2^a)) * ((2:ℝ) / Fintype.card (ZMod (2^a))) := by
  by_cases h : ∃ p : Coeff v (ZMod (2^a)) × ZMod (2^a), witness Z p ≠ 0
  · obtain ⟨q,hq⟩ := h
    let A := (Fintype.card (ZMod (2^a)) : ℝ)
    have hm (x : ZMod (2^a)) :
        A^(t+1) * (∑ p, solution Z x p) = pairCount v (ZMod (2^a)) := by
      simpa only [Fintype.card_option,Fintype.card_fin] using
        (witness_extended hq hex).uniform (axis t x)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_right_comm, ← pow_succ]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum
      (s := (univ : Finset (Coeff v (ZMod (2^a)) × ZMod (2^a))))
      (fun p _ => witness_solution Z p)) (by positivity)).trans_eq
    rw [sum_add_distrib,mul_add, hm,hm,mul_two]
  · push Not at h
    simp only [h,sum_const_zero,mul_zero]
    unfold pairCount
    positivity

theorem dyadic_counts (v a : ℕ) : LocalCounts v (ZMod (2^a)) where
  all := fun _ _ Z => dyadic_all Z
  ordinary := fun _ _ Z hex => dyadic_ordinary Z hex

#print axioms double_zero
#print axioms witness_le_one
#print axioms dyadic_all
#print axioms witness_solution
#print axioms dyadic_ordinary
#print axioms dyadic_counts
end Twelve
end
