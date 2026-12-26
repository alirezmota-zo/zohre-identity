import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! From Legendre projection energy to the weighted tail and dyadic averages.
The analytic projection estimate and the coefficient comparison are inputs. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace WeightedTail

def tail (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑' k, f (k + N)

theorem finite_energy {x a b e t n : ℝ} (ht : 0 ≤ t) (hn : 1 ≤ n)
    (hx : x = a*b+e) (ha : a^2 = n/(4*n-1)) :
    |t*x^2 - t/4*b^2| ≤ (1+t/n)*b^2 + (t+t^2)*e^2 := by
  have ha₁ : 1/4 ≤ a^2 := by rw [ha]; apply (le_div_iff₀ (by linarith)).2; linarith
  have ha₂ : a^2 ≤ 1 := by rw [ha]; apply (div_le_iff₀ (by linarith)).2; linarith
  have ha₃ : a^2 - 1/4 ≤ 1/n := by
    rw [ha]
    have h1 : 0 < n := by linarith
    have h2 : 0 < 4*n-1 := by linarith
    rw [sub_le_iff_le_add, div_le_iff₀ h2]
    field_simp
    nlinarith
  have ht₁ := mul_le_mul_of_nonneg_left ha₁ (mul_nonneg ht (sq_nonneg b))
  have ht₂ := mul_le_mul_of_nonneg_right ha₂ (sq_nonneg b)
  have ht₃ := mul_le_mul_of_nonneg_left ha₃ (mul_nonneg ht (sq_nonneg b))
  rw [hx, abs_le]
  constructor
  · nlinarith [sq_nonneg (a*b+t*e), mul_nonneg ht (sq_nonneg e),
      mul_nonneg (div_nonneg ht (show 0 ≤ n by linarith)) (sq_nonneg b)]
  · simp only [div_eq_mul_inv] at ht₃ ⊢
    nlinarith [sq_nonneg (a*b-t*e)]

theorem tail_energy {x a b e : ℕ → ℝ} (hb : Summable fun n => b n ^ 2)
    (he : Summable fun n => e n ^ 2) {N : ℕ} (hN : 1 ≤ N)
    (hx : ∀ n ≥ N, x n = a n * b n + e n)
    (ha : ∀ n ≥ N, a n ^ 2 = (n : ℝ)/(4*n-1)) {t : ℝ} (ht : 0 ≤ t) :
    |t * tail (fun n => x n ^ 2) N - t/4 * tail (fun n => b n ^ 2) N| ≤
    (1+t/N) * tail (fun n => b n ^ 2) N + (t+t^2)*tail (fun n => e n ^ 2) N := by
  let f := fun k => t*x (k+N)^2 - t/4*b (k+N)^2
  let g := fun k => (1+t/N) * b (k+N)^2 + (t+t^2)*e (k+N)^2
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp (k : ℕ) : |f k| ≤ g k := by
    have hkn : N ≤ k+N := Nat.le_add_left _ _
    have hc : (N:ℝ) ≤ ↑(k+N) := by exact_mod_cast hkn
    refine (finite_energy ht (hn.trans hc) (hx _ hkn) (ha _ hkn)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl (div_le_div_of_nonneg_left ht (by linarith) hc)) (sq_nonneg _)) le_rfl
  have hbs := (summable_nat_add_iff N).mpr hb
  have hes := (summable_nat_add_iff N).mpr he
  have hg : Summable g := (hbs.mul_left _).add (hes.mul_left _)
  have hf : Summable f := (summable_abs_iff).mp
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hp hg)
  have hb₁ := hbs.mul_left (t/4)
  have hx₁ : Summable (fun k => t * x (k+N)^2) := by
    simpa only [f, sub_add_cancel] using hf.add hb₁
  have hbound : |∑' k, f k| ≤ ∑' k, g k := by
    rw [abs_le]
    constructor
    · rw [← tsum_neg]
      exact hg.neg.tsum_le_tsum (fun k => (abs_le.mp (hp k)).1) hf
    · exact hf.tsum_le_tsum (fun k => (abs_le.mp (hp k)).2) hg
  unfold f g at hbound
  rw [hx₁.tsum_sub hb₁, (hbs.mul_left _).tsum_add (hes.mul_left _)] at hbound
  simp only [tsum_mul_left] at hbound
  exact hbound

/-- The mass constant of the Legendre coefficients transfers with factor 1/4.
The scaled error assumption follows from the stronger O(log² N / N²)
square-tail estimate used in the paper. -/
theorem asymptotic {x a b e : ℕ → ℝ} {C : ℝ} (hb : Summable fun n => b n ^ 2)
    (he : Summable fun n => e n ^ 2)
    (hx : ∀ᶠ n in atTop, x n = a n * b n + e n)
    (ha : ∀ᶠ n in atTop, a n ^ 2 = (n : ℝ)/(4*n-1))
    (hproj : Tendsto (fun N : ℕ => Real.log N * tail (fun n => b n ^ 2) N) atTop (𝓝 C))
    (herr : Tendsto (fun N : ℕ => (Real.log N + Real.log N ^ 2) *
      tail (fun n => e n ^ 2) N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => Real.log N * tail (fun n => x n ^ 2) N) atTop (𝓝 (C/4)) := by
  have hs := (tendsto_sum_nat_add (fun n => b n ^ 2)).add
    (hproj.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim : Tendsto (fun N : ℕ =>
      (1+Real.log N/N)*tail (fun n => b n ^ 2) N +
      (Real.log N+Real.log N^2)*tail (fun n => e n ^ 2) N) atTop (𝓝 0) := by
    convert! hs.add herr using 1
    · funext N
      dsimp only [tail]
      ring
    · simp
  have hd : Tendsto (fun N : ℕ => Real.log N * tail (fun n => x n ^ 2) N -
      Real.log N/4*tail (fun n => b n ^ 2) N) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hx.and ha)
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with N hN hn
    exact tail_energy hb he hn (fun n h => (hm n (hN.trans h)).1)
      (fun n h => (hm n (hN.trans h)).2)
      (Real.log_nonneg (by exact_mod_cast hn))
  convert! hd.add (hproj.div_const 4) using 1
  · funext N
    ring
  · simp

/-- Dyadic weighted mass is the difference of two consecutive tails. -/
theorem interval {f : ℕ → ℝ} (hf : Summable f) (N : ℕ) :
    ∑ n ∈ Ico N (2*N), f n = tail f N - tail f (2*N) := by
  rw [sum_Ico_eq_sub _ (by omega)]
  unfold tail
  linarith [hf.sum_add_tsum_nat_add N, hf.sum_add_tsum_nat_add (2*N)]

theorem dyadic_weighted {f : ℕ → ℝ} {C : ℝ} (hf : Summable f)
    (hl : Tendsto (fun N : ℕ => Real.log N * tail f N) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => Real.log N * ∑ n ∈ Ico N (2*N), f n) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hs : Tendsto (fun n : ℕ => tail f (2*n)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add f).comp hd
  have hm := (hl.sub (hl.comp hd)).add (hs.const_mul (Real.log 2))
  rw [sub_self, mul_zero, add_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  dsimp only [Function.comp_apply]
  rw [interval hf, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity : (N : ℝ) ≠ 0)]
  ring

/-- On [N,2N) removing the harmonic weight loses at most a factor two. -/
theorem dyadic {r : ℕ → ℝ} {C : ℝ} (hf : Summable fun n => (r n)^2/n)
    (hl : Tendsto (fun N : ℕ => Real.log N * tail (fun n => (r n)^2/n) N) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => Real.log N * ((∑ n ∈ Ico N (2*N), (r n)^2) / N))
      atTop (𝓝 0) := by
  have hu := (dyadic_weighted hf hl).const_mul 2
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hp : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hp : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    rw [mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hp
    rw [div_eq_mul_inv, sum_mul, mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨lo,hi⟩ := mem_Ico.mp hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn₂ : (n:ℝ) ≤ 2*N := by exact_mod_cast hi.le
    have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ hN' hn']
    nlinarith [mul_le_mul_of_nonneg_left hn₂ (sq_nonneg (r n))]

end WeightedTail
end
#print axioms WeightedTail.finite_energy
#print axioms WeightedTail.tail_energy
#print axioms WeightedTail.asymptotic
#print axioms WeightedTail.interval
#print axioms WeightedTail.dyadic_weighted
#print axioms WeightedTail.dyadic
