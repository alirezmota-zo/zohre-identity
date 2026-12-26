import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact finite counts for twelve independent choices. -/
noncomputable section
namespace Twelve
open Finset
variable {O W G : Type} [Fintype O] [Fintype W] [Fintype G]

def ind (b : Bool) : ℝ := if b then 1 else 0

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]

theorem miss_sum (p : O → ℝ) :
    (∑ h : Fin 12 → O, ∏ l, p (h l)) = (∑ i, p i)^12 := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (ι := Fin 12) (κ := fun _ => O) (fun _ => p)).symm

/-- Union bound on the finite product sample space. -/
theorem avoid [Nonempty O] (bad : O → W → Bool) {u : ℝ}
    (hu : ∀ z, (∑ o, ind (bad o z)) ^ 2 ≤ (Fintype.card O : ℝ)^2 * u)
    (hb : (Fintype.card W : ℝ) * u ^ 6 < 1) :
    ∃ h : Fin 12 → O, ∀ z, ∃ l, bad (h l) z = false := by
  classical
  by_contra! hn
  let miss := fun (h : Fin 12 → O) z => ∏ l, ind (bad (h l) z)
  have hsum (h : Fin 12 → O) : 1 ≤ ∑ z, miss h z := by
    obtain ⟨z,hz⟩ := hn h
    have hbad (l) : bad (h l) z = true := by simpa using hz l
    have he : miss h z = 1 := by simp [miss,hbad,ind]
    rw [← he]
    exact single_le_sum (f := miss h) (fun _ _ => prod_nonneg (fun _ _ => ind_nonneg _)) (mem_univ z)
  have hp : 0 < (Fintype.card O : ℝ)^12 := by positivity
  have htot : (Fintype.card O : ℝ)^12 ≤ (Fintype.card O : ℝ)^12 *
      ((Fintype.card W:ℝ)*u^6) := by
    calc
      _ = ∑ _h : Fin 12 → O, (1:ℝ) := by simp
      _ ≤ ∑ h, ∑ z, miss h z := sum_le_sum (fun h _ => hsum h)
      _ = ∑ z, ∑ h, miss h z := sum_comm
      _ ≤ ∑ _z : W, ((Fintype.card O:ℝ)^2*u)^6 := by
        apply sum_le_sum
        intro z _
        rw [show (∑ h, miss h z) = (∑ i, ind (bad i z))^12 from
          miss_sum (fun i => ind (bad i z)), show 12 = 2*6 by rfl, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (hu z) _
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  exact (mul_lt_mul_of_pos_left hb hp).not_ge (by simpa using htot)

def fibre [DecidableEq G] (a : O → W → G) (o : O) (g : G) : ℝ :=
  ∑ z, if a o z = g then (1:ℝ) else 0

theorem weighted [DecidableEq G] (a : O → W → G) (bad : O → G → Bool)
    (uniform : ∀ z z', (∑ o, ind (bad o (a o z))) = ∑ o, ind (bad o (a o z')))
    (z : W) :
    (∑ p : O × G, fibre a p.1 p.2 * ind (bad p.1 p.2)) =
      (Fintype.card W:ℝ) * (∑ o, ind (bad o (a o z))) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ o, ∑ y, ind (bad o (a o y)) := by
      refine sum_congr rfl (fun o _ => ?_)
      simp only [fibre, sum_mul]
      rw [sum_comm]
      simp
    _ = ∑ _y : W, ∑ o, ind (bad o (a o z)) := by
      rw [sum_comm]
      exact sum_congr rfl (fun y _ => uniform y z)
    _ = _ := by simp

theorem size_bias [DecidableEq G] [Nonempty G]
    (a : O → W → G) (bad : O → G → Bool) {r δ : ℝ} (hr : 0 < r)
    (card : (Fintype.card W:ℝ) = Fintype.card G * r)
    (uniform : ∀ z z', (∑ o, ind (bad o (a o z))) = ∑ o, ind (bad o (a o z')))
    (second : (∑ p : O × G, (fibre a p.1 p.2)^2) ≤
      (Fintype.card O:ℝ) * Fintype.card G * (r^2+r))
    (mass : (∑ p : O × G, ind (bad p.1 p.2)) ≤
      (Fintype.card O:ℝ) * Fintype.card G * δ) (z : W) :
    (∑ o, ind (bad o (a o z)))^2 ≤ (Fintype.card O:ℝ)^2 * ((1+1/r)*δ) := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (O × G))
    (fun p => fibre a p.1 p.2) (fun p => ind (bad p.1 p.2))
  have hind (b : Bool) : ind b ^ 2 = ind b := by cases b <;> simp [ind]
  simp only [hind] at hcs
  rw [weighted a bad uniform z, card, mul_pow] at hcs
  apply (mul_le_mul_iff_right₀ (show 0 < ((Fintype.card G:ℝ)*r)^2 by positivity)).mp
  exact (hcs.trans (mul_le_mul second mass (sum_nonneg fun _ _ => ind_nonneg _)
    (by positivity))).trans_eq (by field_simp)

#print axioms ind_nonneg
#print axioms miss_sum
#print axioms avoid
#print axioms weighted
#print axioms size_bias
end Twelve
end
