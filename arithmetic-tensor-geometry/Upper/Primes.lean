import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A finite supply of pairwise distinct primes

The central binomial coefficient C(2s,s) is at least 2^s and each entire
prime-power contribution to it is at most 2s. Counting its distinct prime
factors avoids asymptotic estimates of the prime-counting function.
-/

namespace Discovery.Upper
open Finset

private theorem central_lower (s : ℕ) : 2^s ≤ Nat.centralBinom s := by
  induction s with
  | zero => simp
  | succ s ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

private theorem central_upper (s : ℕ) (hs : 0 < s) :
    Nat.centralBinom s ≤ (2*s)^(Nat.centralBinom s).primeFactors.card := by
  calc
    _ = ∏ p ∈ (Nat.centralBinom s).primeFactors, p ^ (Nat.centralBinom s).factorization p :=
      (Nat.factorization_prod_pow_eq_self (Nat.centralBinom_ne_zero s)).symm
    _ ≤ ∏ _p ∈ (Nat.centralBinom s).primeFactors, 2*s := by
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ =>
        Nat.pow_factorization_choose_le (n := 2*s) (k := s) (p := p) (by omega))
    _ = _ := prod_const _

private theorem exp_margin (t : ℕ) (ht : 4 ≤ t) : 2*t+1 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t _ ih => rw [pow_succ]; omega

/-- Even after discarding all numbers below 2^(t−1), at least 2^(t−1)
distinct primes are available up to 2^(2t+1). -/
theorem prime_supply {t L : ℕ} (ht : 4 ≤ t) (hl : L ≤ 2^(t-1)) :
    ∃ p : Fin L → ℕ, Function.Injective p ∧
      ∀ i, Nat.Prime (p i) ∧ 2^(t-1) ≤ p i ∧ p i ≤ 2^(2*t+1) := by
  let s := 2^(2*t)
  let P := (Nat.centralBinom s).primeFactors
  have hs : 0 < s := Nat.two_pow_pos _
  have h2 : 2*s = 2^(2*t+1) := (pow_succ' _ _).symm
  have hcount : 2^t ≤ P.card := by
    have hb : 2^s ≤ (2*s)^P.card := (central_lower s).trans (central_upper s hs)
    rw [h2, ← pow_mul] at hb
    have h := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hb
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    calc
      _ = s := by rw [← pow_add, ← two_mul]
      _ ≤ _ := h.trans (Nat.mul_le_mul_right P.card (exp_margin _ ht))
  let Q := P \ range (2^(t-1))
  have hcard : Fintype.card (Fin L) ≤ Fintype.card ↥Q := by
    rw [Fintype.card_fin, Fintype.card_coe]
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_range]
    have hdouble : 2^t = 2 * 2^(t-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective, fun i => ?_⟩
  obtain ⟨hmem, hbig⟩ := mem_sdiff.mp (f i).property
  refine ⟨Nat.prime_of_mem_primeFactors hmem, le_of_not_gt (mt mem_range.mpr hbig), ?_⟩
  rw [← h2]
  exact Nat.le_two_mul_of_factorization_centralBinom_pos
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))

end Discovery.Upper
