import WordSymmetry
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting exceptional ordered word tuples

Ali Reza Motavalli, Independent researcher
For Zohre

The input array is stored by columns. A coefficient vector witnesses
exceptionality when its binary linear form agrees with the carry bit
in every ordinary column. The leading augmented column is ignored.
Formal development assisted by Astra (OpenAI Codex).
-/

noncomputable section
namespace Twelve
open Finset

def agrees (s t : ℕ) : ℝ := if s / 2 % 2 = t % 2 then 1 else 0

theorem four_values (s t a b : ℕ) :
    agrees s t + agrees (s+1) (t+b) +
    (agrees (s+1) (t+a) + agrees (s+2) (t+a+b)) ≤ 3 := by
  unfold agrees
  split_ifs <;> norm_num
  omega

variable {n v : ℕ}

def checkBit (c z : Word n) : ℝ :=
  agrees (∑ i, (z i).toNat) (∑ i, (z i).toNat * (c i).toNat)

def prefixBit (b : Bool) (x : Word n) : Word (n+1) := Fin.cons b x

theorem sum_bit (f : Word (n+1) → ℝ) :
    (∑ z, f z) = ∑ y : Word n, (f (prefixBit false y) + f (prefixBit true y)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, add_comm]
  rfl

theorem two_bits (c : Word (n+2)) (y : Word n) :
    checkBit c (prefixBit false (prefixBit false y)) +
    checkBit c (prefixBit false (prefixBit true y)) +
     (checkBit c (prefixBit true (prefixBit false y)) +
      checkBit c (prefixBit true (prefixBit true y))) ≤ 3 := by
  let s := ∑ i, (y i).toNat
  let t := ∑ i, (y i).toNat * (c i.succ.succ).toNat
  have he (a b : Bool) :
      checkBit c (prefixBit a (prefixBit b y)) =
        agrees (s+a.toNat+b.toNat)
          (t+a.toNat*(c 0).toNat+b.toNat*(c (Fin.succ 0)).toNat) := by
    unfold checkBit prefixBit s t
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1 <;> ring
  simp only [he, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
  exact four_values s t (c 0).toNat (c (Fin.succ 0)).toNat

theorem column_bound (c : Word (n+2)) :
    (∑ z, checkBit c z) ≤ (2:ℝ)^(n+2) * (3/4) := by
  rw [sum_bit, sum_add_distrib, sum_bit, sum_bit, ← sum_add_distrib]
  exact (sum_le_sum (fun y _ => two_bits c y)).trans_eq (by
    simp [Word,pow_add]; ring)

def columnException (Z : Fin v → Word n) : ℝ := by
  classical
  exact if ∃ c : Word n, ∀ i, checkBit c (Z i) = 1 then 1 else 0

theorem exception_union (Z : Fin v → Word n) :
    columnException Z ≤ ∑ c : Word n, ∏ i, checkBit c (Z i) := by
  classical
  have hn (c : Word n) : 0 ≤ ∏ i, checkBit c (Z i) := by
    apply prod_nonneg
    intro i _
    unfold checkBit agrees
    split <;> norm_num
  unfold columnException
  split
  · rename_i h
    obtain ⟨c,hc⟩ := h
    have he : (∏ i, checkBit c (Z i)) = 1 := by simp [hc]
    exact he.symm.le.trans (single_le_sum (f := fun c : Word n => ∏ i, checkBit c (Z i))
      (fun c _ => hn c) (mem_univ c))
  · exact sum_nonneg fun c _ => hn c

theorem exceptional_tuples (n v : ℕ) :
    (∑ Z : Fin v → Word (n+2), columnException Z) ≤
      ((2:ℝ)^v)^(n+2) * 2^(n+2) * (3/4)^v := by
  apply (sum_le_sum (fun Z _ => exception_union Z)).trans
  rw [sum_comm]
  have ht (c : Word (n+2)) :
      (∑ Z : Fin v → Word (n+2), ∏ i, checkBit c (Z i)) ≤
        ((2:ℝ)^(n+2) * (3/4))^v := by
    rw [← Fintype.prod_sum (ι := Fin v) (κ := fun _ => Word (n+2)) (fun _ => checkBit c)]
    rw [prod_const,card_univ,Fintype.card_fin]
    apply pow_le_pow_left₀ _ (column_bound c)
    apply sum_nonneg
    intro z _
    unfold checkBit agrees
    split <;> norm_num
  apply (sum_le_sum (fun c _ => ht c)).trans_eq
  rw [sum_const, card_univ, nsmul_eq_mul, mul_pow, ← pow_mul, Nat.mul_comm (n+2), pow_mul]
  simp [Word]
  ring

#print axioms four_values
#print axioms sum_bit
#print axioms two_bits
#print axioms column_bound
#print axioms exception_union
#print axioms exceptional_tuples
end Twelve
end
