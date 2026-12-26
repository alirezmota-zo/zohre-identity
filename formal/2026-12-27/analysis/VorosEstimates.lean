import VorosDenominator
import VorosDyadic

/-!
# From the sampled expansion to the local L² and tail estimates

The unit-bin sampling bound, coefficient masses and the truncated expansion
are the analytic inputs. The exact factors (L+v)/(D+v) remain in the sums.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Finset

variable {ι κ : Type} {s : Finset ι} {F : Finset κ} {U : ι → κ → ℝ}
    {D f : κ → ℝ} {v Z R : ι → ℝ} {A L B T u : ℝ}

def low (F : Finset κ) (f : κ → ℝ) (u : ℝ) := F.filter fun j => f j ≤ u
def high (F : Finset κ) (f : κ → ℝ) (u : ℝ) := F.filter fun j => ¬f j ≤ u

def term (U : ι → κ → ℝ) (D : κ → ℝ) (v : ι → ℝ) (L : ℝ) (i : ι) (j : κ) :=
  U i j * ((L + v i)/(D j + v i))

/-- Here f j = log γⱼ, D j = L − log(γⱼ/2), v i = log(i/N),
L = log N and T = 3L/5. U is the real oscillatory term with coefficient
m b, before insertion of the logarithmic factor. -/
structure Sampled (s : Finset ι) (F : Finset κ) (Z R v : ι → ℝ) (U : ι → κ → ℝ)
    (D f : κ → ℝ) (L B T : ℝ) : Prop where
  scale : 5 ≤ L
  size : 1 ≤ B
  height : ∀ j ∈ F, f j ≤ T
  gap : ∀ j ∈ F, 2*L/5 ≤ D j
  offset : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1
  error : ∀ i ∈ s, |R i| ≤ B/L
  expansion : ∀ i ∈ s, Z i = R i + ∑ j ∈ F, term U D v L i j
  mass : ∀ u, 3 ≤ u → u ≤ T → ∀ i ∈ s, ∑ j ∈ low F f u, |U i j| ≤ B*u^2
  bins : ∀ u, 3 ≤ u → u ≤ T →
    Sampling s (high F f u) U (s.card * (B*u^2) * exp (-u))

theorem split_sum (H : Sampled s F Z R v U D f L B T) (u : ℝ) (i : ι) (hi : i ∈ s) :
    Z i = (R i + ∑ j ∈ low F f u, term U D v L i j) +
      ∑ j ∈ high F f u, term U D v L i j := by
  rw [H.expansion i hi, add_assoc]
  exact congrArg (R i + ·) (sum_filter_add_sum_filter_not F (fun j => f j ≤ u) _).symm

theorem weighted_tail (H : Sampled s F Z R v U D f L B T) (hu : 3 ≤ u) (ht : u ≤ T) :
    ∑ i ∈ s, (∑ j ∈ high F f u, term U D v L i j)^2 ≤
      100 * (s.card * (B*u^2) * exp (-u)) :=
  high_frequencies (H.bins u hu ht) H.scale
    (fun j hj => H.gap j (mem_filter.mp hj).1) H.offset

theorem sampled_split (H : Sampled s F Z R v U D f L B T) : Split s Z (100*B) T := by
  intro u hu ht
  let P (i : ι) := R i + ∑ j ∈ low F f u, term U D v L i j
  have he (i : ι) (hi : i ∈ s) :
      Z i - P i = ∑ j ∈ high F f u, term U D v L i j := by
    rw [split_sum H u i hi]
    unfold P
    ring
  refine ⟨P,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h0,h1⟩ := H.offset i hi
    have hs := H.scale
    have hb := H.size
    have hh : |∑ j ∈ low F f u, term U D v L i j| ≤ 5 * (B*u^2) := by
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left (H.mass u hu ht i hi) (by norm_num : (0:ℝ) ≤ 5)))
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hd := H.gap j (mem_filter.mp hj).1
      have hp : 0 < D j + v i := by linarith
      rw [term, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hp.le), mul_comm]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    have hr := (H.error i hi).trans (div_le_self (by linarith) (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ u^2 by nlinarith) (show 0 ≤ B by linarith)]
  · rw [sum_congr rfl (fun i hi => congrArg (· ^ 2) (he i hi))]
    exact (weighted_tail H hu ht).trans_eq (by ring)
  · intro huT i hi
    have hz : high F f u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hF,hf⟩ := mem_filter.mp hj
      exact hf (huT.symm ▸ H.height j hF)
    have hh := he i hi
    rw [hz, sum_empty] at hh
    exact (sub_eq_zero.mp hh).symm

/-- The extra log(γ/2) in the correction is included in the sampling
hypothesis. Its bin masses have a square summable majorant. -/
theorem low_correction (H : Sampled s F Z R v U D f L B T)
    (hA : Sampling s (low F f u) (fun i j => U i j * (L-D j)) (s.card*A)) :
    ∑ i ∈ s, ((∑ j ∈ low F f u, term U D v L i j) - ∑ j ∈ low F f u, U i j)^2
      ≤ s.card * (25*A/L^2) := by
  have h := uniform_division hA H.scale
    (fun j hj => H.gap j (mem_filter.mp hj).1) H.offset
  have hs := H.scale
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (sq_pos_of_pos (show 0 < L by linarith))).mpr
  rw [mul_comm, show s.card * (25*A) = 25*(s.card*A) by ring]
  refine le_trans (le_of_eq (congrArg (L^2 * ·) ?_)) h
  refine sum_congr rfl (fun i hi => ?_)
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  have hp : 0 < D j + v i := by
    linarith [H.gap j (mem_filter.mp hj).1, (H.offset i hi).1]
  unfold term
  field_simp
  ring

/-- Explicit squared version of the local approximation, valid for every
cutoff u = log Y in the stated range. -/
theorem local_approximation (H : Sampled s F Z R v U D f L B T)
    (hu : 3 ≤ u) (ht : u ≤ T)
    (hA : Sampling s (low F f u) (fun i j => U i j * (L-D j)) (s.card*A)) :
    ∑ i ∈ s, (Z i - ∑ j ∈ low F f u, U i j)^2 ≤
      3 * s.card * ((B^2+25*A)/L^2 + 100*B*u^2*exp (-u)) := by
  let P (i : ι) := (∑ j ∈ low F f u, term U D v L i j) - ∑ j ∈ low F f u, U i j
  let Q (i : ι) := ∑ j ∈ high F f u, term U D v L i j
  have hpt (i : ι) (hi : i ∈ s) :
      (Z i - ∑ j ∈ low F f u, U i j)^2 ≤ 3 * ((B/L)^2 + P i ^ 2 + Q i ^ 2) := by
    have he : Z i - ∑ j ∈ low F f u, U i j = R i + P i + Q i := by
      rw [split_sum H u i hi]
      unfold P Q
      ring
    rw [he]
    have hr : (R i)^2 ≤ (B/L)^2 := by
      nlinarith [H.error i hi, abs_nonneg (R i), sq_abs (R i)]
    nlinarith only [hr, sq_nonneg (R i - P i),sq_nonneg (R i - Q i),sq_nonneg (P i - Q i)]
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hP : ∑ i ∈ s, P i ^ 2 ≤ s.card * (25*A/L^2) := low_correction H hA
  have hQ : ∑ i ∈ s, Q i ^ 2 ≤ 100 * (s.card * (B*u^2) * exp (-u)) :=
    weighted_tail H hu ht
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hP) hQ) (by norm_num : (0:ℝ) ≤ 3)) ?_
  exact le_of_eq (by ring)

#print axioms split_sum
#print axioms weighted_tail
#print axioms sampled_split
#print axioms low_correction
#print axioms local_approximation
end Voros
