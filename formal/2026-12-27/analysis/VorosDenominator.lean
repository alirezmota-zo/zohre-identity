import VorosTail

/-!
# Retaining the exact denominators in a sampled frequency tail

Section 6. The argument uses a finite-dimensional supremum and a contraction
instead of exchanging an infinite geometric series with a norm. The sampling
bound on unweighted coefficients is an input to this file.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Finset

variable {ι κ : Type} {s : Finset ι} {t : Finset κ} {U : ι → κ → ℝ}
    {D : κ → ℝ} {v : ι → ℝ} {A L : ℝ}

/-- U i j is the real-valued contribution of one ordinate at one sample.
The bin estimates apply also after multiplication by weights of modulus ≤ 1. -/
def Sampling (s : Finset ι) (t : Finset κ) (U : ι → κ → ℝ) (A : ℝ) : Prop :=
  ∀ w : κ → ℝ, (∀ j ∈ t, |w j| ≤ 1) →
    (∑ i ∈ s, (∑ j ∈ t, U i j * w j)^2) ≤ A

def quotient (U : ι → κ → ℝ) (D : κ → ℝ) (v : ι → ℝ) (i : ι) (j : κ) :=
  U i j * (D j / (D j + v i))

theorem uniform_denominator (hU : Sampling s t U A) (hD : ∀ j ∈ t, 2 ≤ D j)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) :
    Sampling s t (quotient U D v) (4*A) := by
  let P := quotient U D v
  let E (w : κ → ℝ) := ∑ i ∈ s, (∑ j ∈ t, P i j * w j)^2
  let S : Set ℝ := {x | ∃ w, (∀ j ∈ t, |w j| ≤ 1) ∧ x = E w}
  have hne : S.Nonempty := ⟨E 0, 0, fun _ _ => by simp, rfl⟩
  have hb : BddAbove S := by
    refine ⟨∑ i ∈ s, (∑ j ∈ t, |P i j|)^2, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    refine sum_le_sum (fun i _ => ?_)
    have hh : |∑ j ∈ t, P i j * w j| ≤ ∑ j ∈ t, |P i j| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => ?_))
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hw j hj)
    nlinarith [abs_nonneg (∑ j ∈ t, P i j * w j), sq_abs (∑ j ∈ t, P i j * w j)]
  have he : sSup S ≤ 2*A + sSup S/2 := by
    apply csSup_le hne
    rintro _ ⟨w,hw,rfl⟩
    let W (j : κ) := 2 / D j * w j
    have hW : ∀ j ∈ t, |W j| ≤ 1 := by
      intro j hj
      have hd : 0 < D j := by linarith [hD j hj]
      rw [show W j = 2 / D j * w j by rfl, abs_mul,
        abs_of_nonneg (show 0 ≤ 2 / D j by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (hw j hj)).trans
        ((div_le_one hd).mpr (hD j hj))
    have hx (i : ι) (hi : i ∈ s) :
        (∑ j ∈ t, P i j * w j)^2 ≤ 2*(∑ j ∈ t, U i j * w j)^2 +
          (2:ℝ)⁻¹ * (∑ j ∈ t, P i j * W j)^2 := by
      let x := ∑ j ∈ t, U i j * w j
      let y := ∑ j ∈ t, P i j * W j
      have hq : ∑ j ∈ t, P i j * w j = x - v i / 2 * y := by
        unfold x y
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl (fun j hj => ?_)
        have hd : 0 < D j := by linarith [hD j hj]
        have hv' := (hv i hi).1
        unfold P quotient W
        field_simp
        ring
      rw [hq]
      change (x - v i/2*y)^2 ≤ 2*x^2 + (2:ℝ)⁻¹*y^2
      have hvs : v i ^ 2 ≤ 1 := by nlinarith [(hv i hi).1, (hv i hi).2]
      nlinarith [sq_nonneg (x + v i/2*y),
        mul_le_mul_of_nonneg_right hvs (sq_nonneg y)]
    refine (sum_le_sum hx).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hu := hU w hw
    have hw' : (∑ i ∈ s, (∑ j ∈ t, P i j * W j)^2) ≤ sSup S :=
      le_csSup hb ⟨W,hW,rfl⟩
    linarith only [hu,hw']
  intro w hw
  exact (le_csSup hb ⟨w,hw,rfl⟩).trans (by linarith only [he])

/-- One estimate applies both to the full weighted tail with U, and to
the approximation correction when U is preweighted by log(γ/2). -/
theorem uniform_division (hU : Sampling s t U A) (hL : 5 ≤ L)
    (hD : ∀ j ∈ t, 2*L/5 ≤ D j) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) :
    L^2 * (∑ i ∈ s, (∑ j ∈ t, U i j / (D j + v i))^2) ≤ 25*A := by
  let w (j : κ) := (2*L/5) / D j
  have hd (j : κ) (hj : j ∈ t) : 2 ≤ D j := by linarith [hD j hj]
  have hL' : 0 < L := by linarith
  have hw (j : κ) (hj : j ∈ t) : |w j| ≤ 1 := by
    have hp : 0 < D j := by linarith [hd j hj]
    unfold w
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hp).mpr (hD j hj)
  have he := uniform_denominator hU hd hv w hw
  have hq : (2*L/5)^2 * (∑ i ∈ s, (∑ j ∈ t, U i j / (D j + v i))^2) ≤ 4*A := by
    rw [mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl (fun i hi => ?_))) he
    rw [← mul_pow, mul_sum]
    congr 1
    refine sum_congr rfl (fun j hj => ?_)
    have hp : 0 < D j := by linarith [hd j hj]
    have hv' := (hv i hi).1
    unfold quotient w
    field_simp
  linarith only [hq]

/-- Keeping the actual log(2n/γ) denominator in the high-frequency part
costs a factor of at most 100 in squared norm, with no additive error. -/
theorem high_frequencies (hU : Sampling s t U A) (hL : 5 ≤ L)
    (hD : ∀ j ∈ t, 2*L/5 ≤ D j) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) :
    (∑ i ∈ s, (∑ j ∈ t, U i j * ((L+v i)/(D j + v i)))^2) ≤ 100*A := by
  have he := uniform_division hU hL hD hv
  refine le_trans ?_ (show (2*L)^2 * (∑ i ∈ s, (∑ j ∈ t, U i j / (D j + v i))^2) ≤
    100*A by linarith only [he])
  rw [mul_sum]
  refine sum_le_sum (fun i hi => ?_)
  have hh : ∑ j ∈ t, U i j * ((L+v i)/(D j + v i)) =
      (L+v i) * ∑ j ∈ t, U i j / (D j + v i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hh, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [(hv i hi).1,(hv i hi).2]

#print axioms uniform_denominator
#print axioms uniform_division
#print axioms high_frequencies
end Voros
