import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-!
# Integral labels for simultaneous tests of equality

For each label, use the Chinese remainder theorem to make one coordinate
one and every other coordinate zero, where each coordinate is a different
prime modulus. Products of any number of labels can then be read modulo
the prime attached to the final site.
-/

namespace Discovery.Upper
open Finset

private theorem selectors {L s : ℕ} (p : Fin L → ℕ)
    (hp : Function.Injective p) (hp' : ∀ i, Nat.Prime (p i))
    (hs : ∀ i, p i ≤ 2^s) :
    ∃ u : Fin L → ℕ, (∀ i, u i ≤ 2^(s*L)) ∧
      (∀ i, u i ≡ 1 [MOD p i]) ∧ (∀ i j, i ≠ j → p j ∣ u i) := by
  let Q := fun i => ∏ j ∈ univ.erase i, p j
  have co (i : Fin L) : (p i).Coprime (Q i) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact (Nat.coprime_primes (hp' i) (hp' j)).mpr
      (fun h => (mem_erase.mp hj).1 (hp h).symm)
  let u := fun i => (Nat.chineseRemainder (co i) 1 0).val
  refine ⟨u, ?_, fun i => (Nat.chineseRemainder (co i) 1 0).property.1, ?_⟩
  · intro i
    have hQ : Q i ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => (hp' j).ne_zero)
    have h := Nat.chineseRemainder_lt_mul (co i) 1 0 (hp' i).ne_zero hQ
    calc
      u i ≤ p i * Q i := h.le
      _ = ∏ j, p j := mul_prod_erase univ p (mem_univ i)
      _ ≤ ∏ _j : Fin L, 2^s :=
        prod_le_prod (fun j _ => Nat.zero_le (p j)) (fun j _ => hs j)
      _ = 2^(s*L) := by simp [pow_mul]
  · intro i j h
    have hdiv : Q i ∣ u i :=
      Nat.modEq_zero_iff_dvd.mp (Nat.chineseRemainder (co i) 1 0).property.2
    exact dvd_trans (dvd_prod_of_mem p (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩)) hdiv

/-- A product is one modulo the requested prime on matching inputs,
and zero modulo that prime as soon as a single input differs. -/
theorem labels {L d s : ℕ} (p : Fin L → ℕ) (hp : Function.Injective p)
    (hp' : ∀ i, Nat.Prime (p i)) (hs : ∀ i, p i ≤ 2^s) :
    ∃ u : Fin L → ℕ, ∀ (x : Fin d → Fin L) (y : Fin L),
      (∏ i, u (x i)) ≤ 2^(s*L*d) ∧
      (∏ i, u (x i)) ≡ (if ∀ i, x i = y then 1 else 0) [MOD p y] := by
  obtain ⟨u, hu, hone, hzero⟩ := selectors p hp hp' hs
  refine ⟨u, fun x y => ⟨?_, ?_⟩⟩
  · calc
      _ ≤ ∏ _i : Fin d, 2^(s*L) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hu (x i))
      _ = 2^(s*L*d) := by simp [pow_mul]
  · by_cases he : ∀ i, x i = y
    · rw [if_pos he]
      simpa only [he, prod_const, card_univ, Fintype.card_fin, one_pow] using (hone y).pow d
    · rw [if_neg he, Nat.modEq_zero_iff_dvd]
      obtain ⟨i, hi⟩ := not_forall.mp he
      exact dvd_trans (hzero _ _ hi) (dvd_prod_of_mem (fun j => u (x j)) (mem_univ i))

end Discovery.Upper
