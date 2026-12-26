import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Lagrange nodes over a commutative coefficient ring

The product, degree estimate and evaluation argument adapt Ali Reza Motavalli's
rational construction in Discovery/Interpolation.lean. Here the coefficients
need not form a field. We use pairwise difference inverses, and construct
them from inverses modulo two when a power of two vanishes.
Formal development assisted by Astra (OpenAI Codex).
-/

set_option autoImplicit false
noncomputable section
namespace DiagonalInterpolation
open Polynomial Finset

variable {S : Type} [CommRing S] {J : Type} [Fintype J] [DecidableEq J]

def basis (node : J → S) (inv : J → J → S) (i : J) : S[X] :=
  ∏ j ∈ univ.erase i, (X - C (node j)) * C (inv i j)

theorem basis_deg (node : J → S) (inv : J → J → S) (i : J) :
    (basis node inv i).natDegree ≤ Fintype.card J - 1 := by
  unfold basis
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ univ.erase i, 1 := by
      apply sum_le_sum
      intro j _
      apply natDegree_mul_le.trans
      rw [natDegree_C, Nat.add_zero]
      exact natDegree_X_sub_C_le _
    _ = Fintype.card J - 1 := by simp

theorem basis_eval (node : J → S) (inv : J → J → S)
    (h : ∀ i j, i ≠ j → (node i - node j) * inv i j = 1) (i j : J) :
    (basis node inv i).eval (node j) = if i = j then 1 else 0 := by
  rw [basis, eval_prod]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    refine prod_eq_one fun k hk => ?_
    simpa only [eval_mul,eval_sub,eval_X,eval_C] using h i k (mem_erase.mp hk).1.symm
  · rw [if_neg hij]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩) (by simp)

/-- A finite geometric correction in the coefficient ring. -/
theorem geometric_correction (e : S) (q : ℕ) :
    (1-e) * (∑ k ∈ range q, e^k) = 1-e^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ',
      ← add_sub_assoc, sub_add_cancel]

/-- Correct an inverse modulo a nilpotent ideal by a finite sum. -/
theorem corrected_inverse (a b : S) (q : ℕ) (h : (1-a*b)^q = 0) :
    a * (b * ∑ k ∈ range q, (1-a*b)^k) = 1 := by
  have he := geometric_correction (1-a*b) q
  rw [sub_sub_cancel, h, sub_zero] at he
  rw [← mul_assoc]
  exact he

/-- Invertibility modulo two suffices when a power of two is zero. -/
theorem lift_inverse (q : ℕ) (hq : (2:S)^q = 0) (a b : S)
    (hb : (2:S) ∣ 1-a*b) : ∃ v : S, a*v = 1 := by
  refine ⟨_,corrected_inverse a b q ?_⟩
  obtain ⟨c,hc⟩ := hb
  rw [hc,mul_pow,hq,zero_mul]

omit [Fintype J] [DecidableEq J] in
/-- Residue-field nodes admit all the inverses used in the Lagrange basis.
The reduction is surjective and its kernel is contained in the ideal (2). -/
theorem inverse_table {K : Type} [Field K] (q : ℕ) (hq : (2:S)^q = 0)
    (red : S →+* K) (hs : Function.Surjective red)
    (hk : ∀ a : S, red a = 0 → (2:S) ∣ a) (node : J → S)
    (hn : Function.Injective (red ∘ node)) :
    ∃ inv : J → J → S, ∀ i j, i ≠ j → (node i - node j) * inv i j = 1 := by
  classical
  have ht (i j : J) : ∃ b : S, i ≠ j → (node i - node j)*b = 1 := by
    by_cases h : i = j
    · exact ⟨0, fun hh => (hh h).elim⟩
    have ha : red (node i - node j) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr (fun he => h (hn he))
    obtain ⟨b,hb⟩ := hs (red (node i - node j))⁻¹
    have he : (2:S) ∣ 1-(node i-node j)*b := by
      apply hk
      rw [map_sub,map_one,map_mul,hb,mul_inv_cancel₀ ha,sub_self]
    obtain ⟨v,hv⟩ := lift_inverse q hq (node i-node j) b he
    exact ⟨v,fun _ => hv⟩
  choose inv hi using ht
  exact ⟨inv,hi⟩

omit [DecidableEq J] in
/-- A sufficiently large residue field supplies both the nodes and their
difference inverses. Only the number of available residue classes enters. -/
theorem nodes_of_residue_card {K : Type} [Field K] [Fintype K] (q : ℕ)
    (hq : (2:S)^q = 0) (red : S →+* K) (hs : Function.Surjective red)
    (hk : ∀ a : S, red a = 0 → (2:S) ∣ a) (hc : Fintype.card J ≤ Fintype.card K) :
    ∃ (node : J → S) (inv : J → J → S),
      ∀ i j, i ≠ j → (node i - node j) * inv i j = 1 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  choose node hn using fun i : J => hs (f i)
  refine ⟨node,inverse_table q hq red hs hk node ?_⟩
  intro i j hij
  apply f.injective
  rw [← hn i, ← hn j]
  exact hij

#print axioms nodes_of_residue_card
#print axioms geometric_correction
#print axioms corrected_inverse
#print axioms lift_inverse
#print axioms inverse_table

#print axioms basis_deg
#print axioms basis_eval
end DiagonalInterpolation
end
