import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith

/-! Bounded-coefficient Kronecker substitution and its linear decoder. -/
noncomputable section
namespace DiagonalInterpolation
open Polynomial Finset
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def pack (w : ℕ) : R[X][X] →+* R[X] := evalRingHom (X^w)

def decode (w : ℕ) (b x : S) : R[X] →ₗ[R] S :=
  Polynomial.lsum fun n =>
    (LinearMap.id : R →ₗ[R] R).smulRight (b^(n%w) * x^(n/w))

theorem decode_single (w : ℕ) (b x : S) (n : ℕ) (a : R) :
    decode w b x (C a * X^n) = algebraMap R S a * (b^(n%w) * x^(n/w)) := by
  rw [C_mul_X_pow_eq_monomial,decode,lsum_apply,sum_monomial_index _ _ (by simp)]
  simp [Algebra.smul_def]

theorem decode_shift (w : ℕ) (b x : S) (i : ℕ) (Q : R[X]) (hq : Q.natDegree < w) :
    decode w b x (Q * (X^w)^i) = aeval b Q * x^i := by
  have hw : 0 < w := Nat.zero_lt_of_lt hq
  rw [Q.as_sum_support_C_mul_X_pow,sum_mul,_root_.map_sum,_root_.map_sum,sum_mul]
  apply sum_congr rfl
  intro n hn
  have hn' := lt_of_le_of_lt (le_natDegree_of_mem_supp n hn) hq
  rw [mul_assoc,←pow_mul,←pow_add,add_comm n,decode_single,Nat.mul_add_mod,
    Nat.mul_add_div hw,Nat.mod_eq_of_lt hn',Nat.div_eq_of_lt hn',add_zero]
  rw [_root_.map_mul,aeval_C,_root_.map_pow,aeval_X,mul_assoc]

theorem decode_pack (w : ℕ) (b x : S) (Q : R[X][X]) (hq : ∀ i, (Q.coeff i).natDegree < w) :
    decode w b x (pack w Q) = eval₂ (aeval b).toRingHom x Q := by
  change _ = eval₂RingHom (aeval b).toRingHom x Q
  rw [Q.as_sum_support_C_mul_X_pow,_root_.map_sum,_root_.map_sum,_root_.map_sum]
  apply sum_congr rfl
  intro i _
  change decode w b x (eval (X^w) (C (Q.coeff i) * X^i)) = eval₂ _ x _
  rw [eval_mul,eval_C,eval_pow,eval_X,decode_shift w b x i _ (hq i),
    eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  rfl

theorem coeff_width_mul {P Q : R[X][X]} {s t : ℕ}
    (hp : ∀ i, (P.coeff i).natDegree ≤ s) (hq : ∀ i, (Q.coeff i).natDegree ≤ t) :
    ∀ i, ((P * Q).coeff i).natDegree ≤ s+t := by
  intro i
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hp j.1) (hq j.2)))

theorem coeff_width_prod {ι : Type} (P : ι → R[X][X]) (s : Finset ι) (u : ℕ)
    (h : ∀ j i, ((P j).coeff i).natDegree ≤ u) :
    ∀ i, ((∏ j ∈ s, P j).coeff i).natDegree ≤ s.card * u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    by_cases hi : i = 0 <;> simp [coeff_one,hi]
  | @insert j s hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,add_mul,one_mul,add_comm]
    exact coeff_width_mul (h j) ih

theorem pack_degree {Q : R[X][X]} (w a u : ℕ) (hq : Q.natDegree ≤ a)
    (h : ∀ i, (Q.coeff i).natDegree ≤ u) : (pack w Q).natDegree ≤ a*w+u := by
  rw [Q.as_sum_support_C_mul_X_pow,_root_.map_sum]
  apply natDegree_sum_le_of_forall_le
  intro n hn
  change (eval (X^w) (C (Q.coeff n) * X^n)).natDegree ≤ _
  rw [eval_mul,eval_C,eval_pow,eval_X,←pow_mul]
  apply natDegree_mul_le.trans
  rw [add_comm]
  apply Nat.add_le_add _ (h n)
  have e : n ≤ a := (le_natDegree_of_mem_supp n hn).trans hq
  apply natDegree_pow_le.trans
  rw [mul_comm a]
  exact (Nat.mul_le_mul_left _ natDegree_X_le).trans (by simpa using Nat.mul_le_mul_left w e)

#print axioms decode_single
#print axioms decode_shift
#print axioms decode_pack
#print axioms coeff_width_mul
#print axioms coeff_width_prod
#print axioms pack_degree
end DiagonalInterpolation
end
