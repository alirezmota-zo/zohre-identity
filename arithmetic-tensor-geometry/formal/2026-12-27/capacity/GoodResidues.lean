import CircuitEnvelope
import WordCollision

/-!
# Many independent residue classes of controlled size

Ali Reza Motavalli, Independent researcher
For Zohre

The input is the aggregate bound on dependent residues from the circuit count.
The size test uses the actual binary-word hash and its second moment.
Formal development assisted by Astra (OpenAI Codex).
-/

noncomputable section
namespace Twelve
open Finset

variable {v : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℝ}

def goodResidues (h : Coeff v G) (r : ℝ) : Finset G :=
  univ.filter fun g => bad h g = false ∧ r/2 ≤ fibre hashWord h g ∧
    fibre hashWord h g ≤ 2*r

theorem fibre_variance
    (card : (Fintype.card (Word v):ℝ) = Fintype.card G * r) :
    (∑ p : Coeff v G × G, (fibre hashWord p.1 p.2 - r)^2) ≤
      (Fintype.card (Coeff v G):ℝ) * Fintype.card G * r := by
  have hsum : (∑ p : Coeff v G × G, fibre hashWord p.1 p.2) =
      (Fintype.card (Coeff v G):ℝ) * (Fintype.card G * r) := by
    rw [Fintype.sum_prod_type]
    have hh (h : Coeff v G) : (∑ g, fibre hashWord h g) = Fintype.card G * r := by
      unfold fibre
      rw [sum_comm, ← card]
      simp
    simp only [hh, sum_const, card_univ, nsmul_eq_mul]
  have hh := second_moment G card
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_assoc, ← sum_mul,
    ← mul_sum, hsum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  linarith

theorem size_indicator (h : Coeff v G) (g : G) (hp : 0 < r) :
    1 ≤ (if g ∈ goodResidues h r then (1:ℝ) else 0) + ind (bad h g) +
      4 * (fibre hashWord h g - r)^2 / r^2 := by
  have hn : 0 ≤ 4 * (fibre hashWord h g - r)^2 / r^2 := by positivity
  have hb := ind_nonneg (bad h g)
  by_cases hh : g ∈ goodResidues h r
  · rw [if_pos hh]
    linarith
  rw [if_neg hh]
  by_cases hd : bad h g = true
  · simp only [ind,hd,if_true]
    linarith
  have hz : bad h g = false := by simpa using hd
  have hs : ¬(r/2 ≤ fibre hashWord h g ∧ fibre hashWord h g ≤ 2*r) := by
    exact fun hm => hh (mem_filter.mpr ⟨mem_univ g,hz,hm⟩)
  have ht : 1 ≤ 4 * (fibre hashWord h g - r)^2 / r^2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    rcases lt_or_ge (fibre hashWord h g) (r/2) with lo|lo
    · nlinarith [sq_nonneg (fibre hashWord h g - r/2), mul_pos hp (sub_pos.mpr lo)]
    · have hi : 2*r < fibre hashWord h g := lt_of_not_ge fun e => hs ⟨lo,e⟩
      nlinarith [sq_nonneg (fibre hashWord h g - 2*r), mul_pos hp (sub_pos.mpr hi)]
  linarith

theorem many_good_residues (hv : 512 ≤ v) (hr : 32 ≤ r) (hu : r ≤ (2*v + 1)/32)
    (card : (Fintype.card (Word v):ℝ) = Fintype.card G * r)
    (mass : (∑ p : Coeff v G × G, ind (bad p.1 p.2)) ≤
      (Fintype.card (Coeff v G):ℝ) * Fintype.card G * circuitBound v r (Fintype.card G)) :
    ∃ h : Coeff v G, (Fintype.card G:ℝ)/2 ≤ (goodResidues h r).card := by
  have hp : 0 < r := by linarith
  have hv' : (2:ℝ)^v = Fintype.card G * r := by simpa [Word] using card
  have hf := combined_failure hv hr hu (by positivity) hv'
  let N : ℝ := (Fintype.card (Coeff v G):ℝ) * Fintype.card G
  have hn : 0 < N := by unfold N; positivity
  have hsum := sum_le_sum (s := (univ : Finset (Coeff v G × G)))
    (fun p _ => size_indicator p.1 p.2 hp)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Nat.cast_mul,
    sum_add_distrib,sum_add_distrib] at hsum
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum] at hsum
  rw [← div_eq_mul_inv] at hsum
  have hdev : 4 * (∑ p : Coeff v G × G, (fibre hashWord p.1 p.2 - r)^2) / r^2 ≤ N*(4/r) := by
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fibre_variance card) (by norm_num : (0:ℝ) ≤ 4))
      (sq_nonneg r)).trans_eq
    change 4 * (N*r) / r^2 = N * (4/r)
    field_simp
  by_contra! hx
  have hgood : (∑ p : Coeff v G × G, if p.2 ∈ goodResidues p.1 r then (1:ℝ) else 0) ≤ N/2 := by
    rw [Fintype.sum_prod_type]
    have hinner (h : Coeff v G) :
        (∑ g : G, if g ∈ goodResidues h r then (1:ℝ) else 0) ≤ (Fintype.card G:ℝ)/2 := by
      rw [← sum_filter]
      simpa using (hx h).le
    exact (sum_le_sum (fun h _ => hinner h)).trans_eq (by
      rw [sum_const, card_univ, nsmul_eq_mul]; unfold N; ring)
  have ht := mul_lt_mul_of_pos_left hf hn
  unfold N at *
  linarith

#print axioms fibre_variance
#print axioms size_indicator
#print axioms many_good_residues
end Twelve
end
