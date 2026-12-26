import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Divergent samples on a disk
Part of the uniqueness argument for triangle products. The Jensen inequality here
retains the different radii of the selected zeros. The estimate of the circle
average follows the proof of AnalyticOnNhd.sum_divisor_le in Mathlib's
JensenFormula.lean (Stefan Kebekus, Apache 2.0).
Formal development assisted by OpenAI Codex.
-/

noncomputable section
namespace SparseTriangle
open Filter MeasureTheory MeromorphicOn Metric Set Topology

theorem radius_bound {R d : ℝ} (hr : 0 < R) (hr' : R ≤ 1)
    (hd : 0 < d) (hdr : d ≤ R) : R - d ≤ Real.log (R * d⁻¹) := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hd hr)
  have ht : R - d ≤ 1 - d / R := by
    rw [← sub_nonneg]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hdr)]
  rw [← div_eq_mul_inv, ← inv_div, Real.log_inv]
  linarith

theorem positive_weight {f : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (ha : AnalyticOnNhd ℂ f (closedBall c |R|)) (hc : f c ≠ 0)
    (hz : z ∈ closedBall c |R|) (hzero : f z = 0) :
    1 ≤ (divisor f (closedBall c |R|) z : ℝ) := by
  have hc' : c ∈ closedBall c |R| := by simp
  have hn := ha.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall c |R|).isPreconnected hc' hz
    (by rw [(ha c hc').analyticOrderAt_eq_zero.mpr hc]; simp)
  obtain ⟨n, he⟩ := ENat.ne_top_iff_exists.mp hn
  have hne := (ha z hz).analyticOrderAt_ne_zero.mpr hzero
  rw [← he] at hne
  have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by simpa using hne)
  rw [ha.divisor_apply hz, ← he]
  simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hpos)

/-- A bounded holomorphic function on a neighborhood of the closed disk
controls the total distance of any finite subset of zeros from the circle. -/
theorem finite_jensen {f : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hr : 0 < R) (hr' : R ≤ 1) (hm : 1 ≤ M)
    (ha : AnalyticOnNhd ℂ f (closedBall c |R|)) (hc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c |R| ∧ f z = 0) :
    ∑ z ∈ s, (R - ‖c-z‖) ≤ Real.log M - Real.log ‖f c‖ := by
  classical
  let D := divisor f (closedBall c |R|)
  let w (z : ℂ) := (D z : ℝ) * Real.log (R * ‖c-z‖⁻¹)
  have hint : Real.circleAverage (fun z => Real.log ‖f z‖) c R ≤ Real.log M := by
    apply Real.circleAverage_mono_on_of_le_circle
    · exact (ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    · intro z hz
      obtain he | hp := eq_zero_or_norm_pos (f z)
      · simpa [he] using Real.log_nonneg hm
      · exact Real.log_le_log hp (hb z hz)
  rw [ha.circleAverage_log_norm hr.ne' hc, ← le_sub_iff_add_le] at hint
  have hw (z : ℂ) : 0 ≤ w z := by
    by_cases hz : z ∈ closedBall c |R|
    · have hd : ‖c-z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm', abs_of_pos hr] using hz
      refine mul_nonneg (by exact_mod_cast (show 0 ≤ D z from ha.divisor_nonneg z)) ?_
      by_cases he : c = z
      · simp [he]
      have hd0 : 0 < ‖c-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      exact (sub_nonneg.mpr hd).trans (radius_bound hr hr' hd0 hd)
    · simp [w, D, hz]
  have hsupp : (Function.support w).Finite :=
    (D.finiteSupport (isCompact_closedBall ..)).subset (by
      intro z h
      by_contra he
      have : D z = 0 := by simpa [Function.mem_support] using he
      exact h (by simp [w,this]))
  let t := s ∪ hsupp.toFinset
  have ht : Function.support w ⊆ ↑t := by
    intro z hz
    exact Finset.mem_union_right _ (hsupp.mem_toFinset.mpr hz)
  calc
    _ ≤ ∑ z ∈ s, w z := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hd,hz'⟩ := hs z hz
      have he : c ≠ z := fun e => hc (e.symm ▸ hz')
      have hd0 : 0 < ‖c-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hd' : ‖c-z‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm', abs_of_pos hr] using hd
      have hlog := radius_bound hr hr' hd0 hd'
      exact hlog.trans (le_mul_of_one_le_left ((sub_nonneg.mpr hd').trans hlog)
        (positive_weight ha hc hd hz'))
    _ ≤ ∑ z ∈ t, w z := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun z _ _ => hw z)
    _ = ∑ᶠ z, w z := (finsum_eq_sum_of_support_subset w ht).symm
    _ ≤ _ := hint

def node (x : ℝ) : ℂ := ↑(1 - 2 * x⁻¹)

theorem node_injective : Function.Injective node := by
  intro x y e
  have h : 1 - 2 * x⁻¹ = 1 - 2 * y⁻¹ := Complex.ofReal_injective e
  exact inv_injective (by linarith : x⁻¹ = y⁻¹)

theorem inverse_small {x : ℝ} (hx : 4 < x) : 0 < x⁻¹ ∧ x⁻¹ < 1/4 := by
  have hp : 0 < x := by linarith
  exact ⟨inv_pos.mpr hp, by rw [inv_eq_one_div]; gcongr⟩

theorem node_distance {x c : ℝ} (hx : 4 < x) (hc : c < 1/2) :
    ‖(c : ℂ) - node x‖ = 1 - c - 2 * x⁻¹ := by
  rw [node, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg]
  · ring
  · linarith [(inverse_small hx).2]

/-- If the analytic function does not vanish at c, the reciprocal sum on the
distinct tail nodes converges. R is selected separately for each finite set. -/
theorem summable_samples {f : ℂ → ℂ} {x : ℕ → ℝ} {c M : ℝ}
    (ha : AnalyticOnNhd ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (hm : 1 ≤ M) (hc : 0 ≤ c) (hc' : c < 1/2) (hne : f c ≠ 0)
    (hi : Function.Injective x) (hx : ∀ i, 4 < x i) (hz : ∀ i, f (node (x i)) = 0) :
    Summable (fun i => (x i)⁻¹) := by
  classical
  apply summable_of_sum_le (c := Real.log M - Real.log ‖f c‖)
  · exact fun i => (inverse_small (hx i)).1.le
  intro u
  obtain ⟨k,_,hk⟩ := (insert 0 u : Finset ℕ).exists_min_image (fun i => (x i)⁻¹)
    (Finset.insert_nonempty _ _)
  let R := 1 - c - (x k)⁻¹
  have hs := inverse_small (hx k)
  have hr : 0 < R := by unfold R; linarith
  have hr' : R ≤ 1 := by unfold R; linarith
  have hsub : closedBall (c : ℂ) |R| ⊆ ball 0 1 := by
    intro z h
    rw [mem_closedBall, abs_of_pos hr] at h
    rw [mem_ball]
    have hnc : dist (c : ℂ) 0 = c := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    apply (dist_triangle z c 0).trans_lt
    rw [hnc]
    unfold R at h
    linarith
  let y (i : ℕ) := node (x i)
  have hy : Function.Injective y := node_injective.comp hi
  have ht (i : ℕ) (hu : i ∈ u) : (x i)⁻¹ ≤ R - ‖(c : ℂ) - y i‖ := by
    have hki : (x k)⁻¹ ≤ (x i)⁻¹ := hk i (Finset.mem_insert_of_mem hu)
    unfold y R
    rw [node_distance (hx i) hc']
    linarith
  have hmemb : ∀ z ∈ u.image y, z ∈ closedBall (c : ℂ) |R| ∧ f z = 0 := by
    intro z h
    obtain ⟨i, hu, rfl⟩ := Finset.mem_image.mp h
    refine ⟨?_, hz i⟩
    rw [mem_closedBall, abs_of_pos hr, dist_eq_norm']
    linarith [(inverse_small (hx i)).1, ht i hu]
  have hj := finite_jensen hr hr' hm (ha.mono hsub) hne
    (fun z h => hb z (hsub (sphere_subset_closedBall h))) (u.image y) hmemb
  rw [Finset.sum_image hy.injOn] at hj
  exact (Finset.sum_le_sum ht).trans hj

theorem disk_vanish {f : ℂ → ℂ} {x : ℕ → ℝ} {M : ℝ}
    (ha : AnalyticOnNhd ℂ f (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (hi : Function.Injective x) (hx : Tendsto x atTop atTop)
    (hd : ¬ Summable (fun i => (x i)⁻¹)) (hz : ∀ᶠ i in atTop, f (node (x i)) = 0)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/2) : f c = 0 := by
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hx.eventually (eventually_gt_atTop 4)).and hz)
  apply hd
  apply (summable_nat_add_iff N).mp
  have hk (i : ℕ) := hN (i + N) (Nat.le_add_left _ _)
  exact summable_samples (x := fun i => x (i + N)) ha
    (fun z h => (hb z h).trans (le_max_right 1 M)) (le_max_left 1 M) hc hc' hn
    (fun _ _ h => Nat.add_right_cancel (hi h)) (fun i => (hk i).1) (fun i => (hk i).2)

#print axioms radius_bound
#print axioms positive_weight
#print axioms finite_jensen
#print axioms node_injective
#print axioms inverse_small
#print axioms node_distance
#print axioms summable_samples
#print axioms disk_vanish
end SparseTriangle
end
