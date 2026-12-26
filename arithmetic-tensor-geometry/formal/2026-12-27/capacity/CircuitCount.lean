import CircuitWitness
import CircuitEnvelope

/-!
# From local circuit counts to a bound on the dependent residue mass

Ali Reza Motavalli, Independent researcher
For Zohre

The two local bounds concern one fixed ordered array of words at a time.
The support argument, factorial normalization, exceptional tuple count,
finite summation and exponential estimates are explicit.
Formal development assisted by Astra (OpenAI Codex).
-/

noncomputable section
namespace Twelve
open Finset Real

variable {v t : ℕ} {G : Type} [AddCommGroup G] [Fintype G] {r : ℝ}

def pairCount (v : ℕ) (G : Type) [Fintype G] : ℝ :=
  (Fintype.card (Coeff v G) : ℝ) * Fintype.card G

/-- Local evaluation estimates with A = |G|. For each ordered tuple,
the frequencies of its witnesses are bounded by 1/A^t and, absent
an ordinary-coordinate carry relation, by 2/A^(t+1). -/
structure LocalCounts (v : ℕ) (G : Type) [AddCommGroup G] [Fintype G] : Prop where
  all : ∀ (t : ℕ), 2 ≤ t → ∀ Z : Fin v → Word t,
    (Fintype.card G:ℝ)^t * (∑ p : Coeff v G × G, witness Z p) ≤ pairCount v G
  ordinary : ∀ (t : ℕ), 2 ≤ t → ∀ Z : Fin v → Word t, columnException Z = 0 →
    (Fintype.card G:ℝ)^t * (∑ p : Coeff v G × G, witness Z p) ≤
      pairCount v G * ((2:ℝ) / Fintype.card G)

omit [Fintype G] in
theorem witness_indicator (p : Coeff v G × G) :
    ind (bad p.1 p.2) ≤ ∑ t ∈ range (Fintype.card (Word v)),
      (∑ Z : Fin v → Word t, witness Z p) / (Nat.factorial t : ℝ) := by
  have h (t : ℕ) : 0 ≤ (∑ Z : Fin v → Word t, witness Z p) / (Nat.factorial t : ℝ) :=
    div_nonneg (sum_nonneg fun Z _ => witness_nonneg Z p) (by positivity)
  by_cases hd : Dependent p.1 p.2
  · obtain ⟨t,ht,hz⟩ := ordered_witnesses p hd
    have hp : (0:ℝ) < Nat.factorial t := by positivity
    have he : ind (bad p.1 p.2) = 1 := by simp [ind,bad,hd]
    rw [he]
    refine le_trans ?_ (single_le_sum (f := fun j => (∑ Z : Fin v → Word j, witness Z p) /
      (Nat.factorial j : ℝ)) (fun j _ => h j) ht)
    rwa [le_div_iff₀ hp, one_mul]
  · have he : ind (bad p.1 p.2) = 0 := by simp [ind,bad,hd]
    rw [he]
    exact sum_nonneg (fun j _ => h j)

theorem LocalCounts.each (hc : LocalCounts v G) (ht : 2 ≤ t) (Z : Fin v → Word t) :
    (Fintype.card G:ℝ)^t * (∑ p : Coeff v G × G, witness Z p) ≤
      pairCount v G * ((2:ℝ) / Fintype.card G + columnException Z) := by
  by_cases h : columnException Z = 0
  · simpa [h] using hc.ordinary t ht Z h
  · have he : columnException Z = 1 := by
      unfold columnException at *
      split <;> simp_all
    refine (hc.all t ht Z).trans ?_
    rw [he, mul_add, mul_one]
    exact le_add_of_nonneg_left (by unfold pairCount; positivity)

theorem LocalCounts.layer (hc : LocalCounts v G) (hr : 0 ≤ r)
    (card : (2:ℝ)^v = Fintype.card G * r) (t : ℕ) :
    (∑ Z : Fin v → Word t, ∑ p : Coeff v G × G, witness Z p) ≤
      pairCount v G * (r^t * ((2:ℝ) / Fintype.card G) + (2*r)^t * (3/4)^v) := by
  by_cases ht : 2 ≤ t
  · have hcnt : (Fintype.card (Fin v → Word t) : ℝ) = ((2:ℝ)^v)^t := by
      simp only [Word, Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
        Nat.cast_ofNat,← pow_mul, Nat.mul_comm t v]
    have hex : (∑ Z : Fin v → Word t, columnException Z) ≤
        ((2:ℝ)^v)^t * 2^t * (3/4)^v := by
      obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le ht
      rw [he,Nat.add_comm 2]
      exact exceptional_tuples n v
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (Fintype.card G:ℝ)^t by positivity)).mp
    rw [mul_sum]
    refine (sum_le_sum (fun Z _ => hc.each ht Z)).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcnt]
    have hp : 0 ≤ pairCount v G := by unfold pairCount; positivity
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hex) hp).trans_eq ?_
    rw [card,mul_pow,mul_pow]
    ring
  · have he (Z : Fin v → Word t) (p : Coeff v G × G) : witness Z p = 0 := by
      simp [witness,ht]
    simp only [he, sum_const_zero]
    unfold pairCount
    positivity

theorem LocalCounts.dependent_count (hc : LocalCounts v G) (hr : 0 ≤ r)
    (card : (2:ℝ)^v = Fintype.card G * r) :
    (∑ p : Coeff v G × G, ind (bad p.1 p.2)) ≤
      pairCount v G * circuitBound v r (Fintype.card G) := by
  let m := Fintype.card (Word v)
  let A := (Fintype.card G:ℝ)
  have hv := sum_le_sum (s := univ) (fun p _ => witness_indicator (v := v) (G := G) p)
  refine hv.trans ?_
  rw [sum_comm]
  have hb (t : ℕ) :
      (∑ p : Coeff v G × G, (∑ Z : Fin v → Word t, witness Z p) / (Nat.factorial t:ℝ)) ≤
      pairCount v G * ((2/A)*(r^t/(Nat.factorial t:ℝ)) +
        (3/4)^v*((2*r)^t/(Nat.factorial t:ℝ))) := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    apply (mul_le_mul_of_nonneg_right (hc.layer hr card t)
      (show 0 ≤ (Nat.factorial t:ℝ)⁻¹ by positivity)).trans_eq
    unfold A
    ring
  apply (sum_le_sum (fun t _ => hb t)).trans
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hp : 0 ≤ pairCount v G := by unfold pairCount; positivity
  apply mul_le_mul_of_nonneg_left _ hp
  have h₁ := mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hr m)
    (show 0 ≤ 2/A by unfold A; positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (sum_le_exp_of_nonneg (show 0 ≤ 2*r by positivity) m)
    (show 0 ≤ ((3:ℝ)/4)^v by positivity)
  apply (add_le_add h₁ h₂).trans_eq
  unfold circuitBound A
  ring

theorem LocalCounts.mass (hc : LocalCounts v G) (hv : 512 ≤ v) (hr : 32 ≤ r)
    (hu : r ≤ (2*v + 1)/32) (card : (2:ℝ)^v = Fintype.card G * r) :
    (∑ p : Coeff v G × G, ind (bad p.1 p.2)) ≤
      (Fintype.card (Coeff v G):ℝ) * Fintype.card G * exp (-(v:ℝ)/8) := by
  exact (hc.dependent_count (by linarith) card).trans
    (mul_le_mul_of_nonneg_left (circuit_envelope hv hr hu (by positivity) card)
      (by unfold pairCount; positivity))

#print axioms witness_indicator
#print axioms LocalCounts.each
#print axioms LocalCounts.layer
#print axioms LocalCounts.dependent_count
#print axioms LocalCounts.mass
end Twelve
end
