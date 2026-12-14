import Capacity.Weights
import Capacity.Base
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A small integer solution to the directional equations

A family of squarefree monomials of degree d has one image polynomial for
each retained set I of d-r positions. Its coefficients lie in an explicit
integer interval. Colliding two families in the finite array of these
coefficients gives a nonzero solution having values in {-1,0,1}.
-/

namespace Capacity
open MvPolynomial
noncomputable section

variable {m p a d r : ℕ}

private theorem sum_natAbs_le {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Convolving an array bounded by B with the coefficients of Q. -/
private theorem mul_coeff_bound (P Q : MvPolynomial (Fin p) ℤ) {B : ℕ}
    (hP : ∀ v, (P.coeff v).natAbs ≤ B) (w : Fin p →₀ ℕ) :
    ((P * Q).coeff w).natAbs ≤ B * ∑ v ∈ Q.support, (Q.coeff v).natAbs := by
  conv_lhs => rw [Q.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  refine (sum_natAbs_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [MvPolynomial.coeff_mul_monomial']
  split
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (hP _)
  · simp

private theorem prod_coeff_bound (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (hnorm : ∀ i, ∑ v ∈ (Φ i).support, ((Φ i).coeff v).natAbs ≤ 2^p)
    (s : Finset (Fin m)) (w : Fin p →₀ ℕ) :
    ((∏ i ∈ s, Φ i).coeff w).natAbs ≤ 2 ^ (p * s.card) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    rw [Finset.prod_empty, MvPolynomial.coeff_one]
    split <;> simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm (Φ i), Finset.card_insert_of_notMem hi,
      Nat.mul_add, Nat.mul_one, pow_add]
    exact (mul_coeff_bound _ (Φ i) ih w).trans (Nat.mul_le_mul_left _ (hnorm i))

private def layer (m d : ℕ) : Finset (Finset (Fin m)) :=
  Finset.powersetCard d Finset.univ

private theorem card_layer (m d : ℕ) : (layer m d).card = m.choose d := by
  simp only [layer, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem mem_layer {A : Finset (Fin m)} : A ∈ layer m d ↔ A.card = d := by
  simp [layer]

private def row (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (s : Finset (Finset (Fin m))) (I : Finset (Fin m)) : MvPolynomial (Fin p) ℤ :=
  ∑ A ∈ s.filter (fun A => I ⊆ A), ∏ i ∈ A \ I, Φ i

private theorem row_bounds (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (hdeg : ∀ i, (Φ i).totalDegree ≤ a)
    (hnorm : ∀ i, ∑ v ∈ (Φ i).support, ((Φ i).coeff v).natAbs ≤ 2^p)
    (hr : r ≤ d) {s : Finset (Finset (Fin m))} (hs : s ⊆ layer m d)
    {I : Finset (Fin m)} (hI : I.card = d - r) :
    (row Φ s I).totalDegree ≤ a*r ∧
      ∀ v, ((row Φ s I).coeff v).natAbs ≤ m.choose d * 2^(p*r) := by
  have hsize : ∀ A ∈ s.filter (fun A => I ⊆ A), (A \ I).card = r := by
    intro A hA
    obtain ⟨hmem, hsub⟩ := Finset.mem_filter.mp hA
    rw [Finset.card_sdiff_of_subset hsub, mem_layer.mp (hs hmem), hI]
    omega
  constructor
  · refine MvPolynomial.totalDegree_finsetSum_le fun A hA =>
      (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ a (fun i _ => hdeg i)).trans ?_
    rw [hsize A hA, smul_eq_mul, Nat.mul_comm]
  · intro v
    unfold row
    rw [MvPolynomial.coeff_sum]
    refine (sum_natAbs_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2^(p*r)) ?_).trans ?_
    · intro A hA
      rw [← hsize A hA]
      exact prod_coeff_bound Φ hnorm _ v
    · rw [smul_eq_mul, ← card_layer]
      exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (Finset.card_le_card hs))

private def pack (B : ℕ) (z : ℤ) (hz : z.natAbs ≤ B) : Fin (1 + 2*B) :=
  ⟨(z+B).toNat, by omega⟩

private theorem pack_inj {B : ℕ} {x y : ℤ} {hx : x.natAbs ≤ B} {hy : y.natAbs ≤ B}
    (heq : pack B x hx = pack B y hy) : x = y := by
  have h : (x + B).toNat = (y+B).toNat := congrArg Fin.val heq
  omega

private def bit (s : Finset (Finset (Fin m))) (A : Finset (Fin m)) : ℤ :=
  if A ∈ s then 1 else 0

private theorem bit_row (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (s : Finset (Finset (Fin m))) (I : Finset (Fin m)) :
    jet (fun A => MvPolynomial.C (bit s A)) I Φ = row Φ s I := by
  let P := (Finset.univ : Finset (Finset (Fin m))).filter (fun A => I ⊆ A)
  have heq : P.filter (fun A => A ∈ s) = s.filter (fun A => I ⊆ A) := by
    ext A
    simp [P, and_comm]
  unfold row jet
  conv_rhs => rw [← heq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A ∈ s <;> simp [bit, hA]

/-- The integral coefficient form of the multiaffine directional equations.
I is the set of degree-one X factors retained in the coefficient of t^r.
The final identity is a polynomial identity in all p parameters. -/
theorem small (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (hdeg : ∀ i, (Φ i).totalDegree ≤ a)
    (hnorm : ∀ i, ∑ v ∈ (Φ i).support, ((Φ i).coeff v).natAbs ≤ 2^p)
    (hr : r ≤ d)
    (hcount : (1 + 2 * m.choose d * 2^(p*r)) ^
      (m.choose (d-r) * (p+a*r).choose p) < 2 ^ m.choose d) :
    ∃ c : Finset (Fin m) → ℤ,
      (∃ A, c A ≠ 0) ∧
      (∀ A, (c A).natAbs ≤ 1) ∧
      (∀ A, A.card ≠ d → c A = 0) ∧
      ∀ I : Finset (Fin m), I.card = d-r →
        jet (fun A => MvPolynomial.C (c A)) I Φ = 0 := by
  classical
  obtain ⟨W, hW, hsupp⟩ := card_degree (p := p) (n := a*r)
  let J := layer m d
  let K := layer m (d-r)
  let B := m.choose d * 2^(p*r)
  have hrow (s : ↥J.powerset) (I : ↥K) :=
    row_bounds Φ hdeg hnorm hr (Finset.mem_powerset.mp s.property) (mem_layer.mp I.property)
  let f : ↥J.powerset → (↥K × ↥W) → Fin (1 + 2*B) :=
    fun s q => pack B ((row Φ s.val q.1.val).coeff q.2.val) ((hrow s q.1).2 q.2.val)
  have hc : Fintype.card ((↥K × ↥W) → Fin (1+2*B)) < Fintype.card ↥J.powerset := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Finset.card_powerset]
    dsimp only [K, J, B]
    rw [card_layer, card_layer, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hW)) hcount
  obtain ⟨s,t,hst,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have share (I : ↥K) : row Φ s.val I.val = row Φ t.val I.val := by
    apply MvPolynomial.ext
    intro v
    by_cases hv : v ∈ W
    · exact pack_inj (congrFun heq (I, ⟨v,hv⟩))
    · have zero (u : ↥J.powerset) : (row Φ u.val I.val).coeff v = 0 := by
        by_contra hn
        apply hv
        exact hsupp _ ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans
          (hrow u I).1)
      rw [zero, zero]
  refine ⟨fun A => bit s.val A - bit t.val A, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    apply hst
    apply Subtype.ext
    apply Finset.ext
    intro A
    specialize h A
    by_cases hs : A ∈ s.val <;> by_cases ht : A ∈ t.val <;> simp [bit,hs,ht] at h ⊢
  · intro A
    by_cases hs : A ∈ s.val <;> by_cases ht : A ∈ t.val <;> simp [bit, hs, ht]
  · intro A hA
    have hn (u : ↥J.powerset) : A ∉ u.val :=
      fun hu => hA (mem_layer.mp (Finset.mem_powerset.mp u.property hu))
    simp [bit, hn s, hn t]
  · intro I hI
    have hh : jet (fun A => MvPolynomial.C (bit s.val A)) I Φ =
        jet (fun A => MvPolynomial.C (bit t.val A)) I Φ := by
      rw [bit_row, bit_row]
      exact share ⟨I, mem_layer.mpr hI⟩
    simp only [jet, map_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hh

end
end Capacity
