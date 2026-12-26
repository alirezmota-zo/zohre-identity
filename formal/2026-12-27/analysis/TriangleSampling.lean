import TriangleOrders

/-!
# Uniqueness from a divergent sequence of triangle products

We assume the ordinary one-function analytic inputs: an entire function
f(z) = F(iz) with its paired Hadamard representation, normalized at 1/2,
and a real-on-the-ray logarithm on Re z > 1 with cubic growth.
The latter bound is weaker than O(|z|² log(2+|z|)) on that half-plane.
Formal development assisted by OpenAI Codex.
-/

noncomputable section
namespace SparseTriangle
open Filter Metric Set Topology

structure LogData (f : ℂ → ℂ) where
  L : ℂ → ℂ
  hol : ∀ z : ℂ, 1 < z.re → AnalyticAt ℂ L z
  repr : ∀ z : ℂ, 1 < z.re → Complex.exp (L z) = f z
  real : ∀ x : ℝ, 1 < x → ∃ t : ℝ, L x = t
  C : ℝ
  bound : ∀ z : ℂ, 1 < z.re → ‖L z‖ ≤ C * ‖z‖ ^ 3

def gap (L : ℂ → ℂ) (z : ℂ) := (L z + L (7*z)) - (L (5*z) + L (5*z))

def chart (z : ℂ) : ℂ := 2 / (1 - z)

def diskTest (A B : ℂ → ℂ) (z : ℂ) :=
  (1-z)^3 * (gap A (chart z) - gap B (chart z))

theorem disk_ne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1-z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h] at hz
  simp at hz

theorem chart_halfplane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 < (chart z).re := by
  have hp := Complex.normSq_pos.mpr (disk_ne hz)
  have h : Complex.normSq z < 1 := by
    rw [← Complex.sq_norm]
    rw [mem_ball, dist_zero_right] at hz
    nlinarith [norm_nonneg z]
  rw [chart, Complex.div_re]
  norm_num
  rw [lt_div_iff₀ hp]
  rw [Complex.normSq_apply] at h ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith

theorem chart_node {x : ℝ} (hx : 0 < x) : chart (node x) = x := by
  have h : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [chart, node, Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  field_simp

variable {f g : ℂ → ℂ}

theorem LogData.gap_ray (A : LogData f) {x : ℝ} (hx : 1 < x) :
    ∃ t : ℝ, gap A.L x = t ∧ triangle f x = ↑(Real.exp t) := by
  obtain ⟨a,ha⟩ := A.real x hx
  obtain ⟨b,hb⟩ := A.real (7*x) (by linarith)
  obtain ⟨c,hc⟩ := A.real (5*x) (by linarith)
  push_cast at hb hc
  refine ⟨a+b-(c+c), ?_, ?_⟩
  · rw [gap, ha,hb,hc]
    push_cast
    rfl
  · rw [triangle, ← A.repr x (by simpa using hx),
      ← A.repr (7*x) (by norm_num; linarith),
      ← A.repr (5*x) (by norm_num; linarith),
      ha, hb, hc, Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_add, Complex.exp_sub, Complex.exp_add, Complex.exp_add, sq]

theorem test_iff (A : LogData f) (B : LogData g) {x : ℝ} (hx : 1 < x) :
    diskTest A.L B.L (node x) = 0 ↔ triangle f x = triangle g x := by
  obtain ⟨a,ha,ht⟩ := A.gap_ray hx
  obtain ⟨b,hb,hu⟩ := B.gap_ray hx
  have hn : (1 : ℂ) - node x ≠ 0 := by
    rw [node, Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel]
    have : 0 < x := by linarith
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [diskTest, chart_node (by linarith), ha, hb, ht, hu, mul_eq_zero,
    or_iff_right (pow_ne_zero 3 hn), sub_eq_zero, Complex.ofReal_injective.eq_iff,
    Complex.ofReal_injective.eq_iff, Real.exp_injective.eq_iff]

theorem LogData.gap_hol (A : LogData f) {w : ℂ} (hw : 1 < w.re) :
    AnalyticAt ℂ (gap A.L) w := by
  have hh (c : ℂ) (hc : 1 < (c*w).re) :
      AnalyticAt ℂ (fun z : ℂ => A.L (c*z)) w :=
    (A.hol (c*w) hc).comp (f := fun z => c*z) (analyticAt_const.mul analyticAt_id)
  have h5 := hh 5 (by norm_num; linarith)
  exact ((A.hol w hw).add (hh 7 (by norm_num; linarith))).sub (h5.add h5)

theorem hol_test (A : LogData f) (B : LogData g) :
    AnalyticOnNhd ℂ (diskTest A.L B.L) (ball 0 1) := by
  intro z hz
  have h : AnalyticAt ℂ (fun u : ℂ => 1-u) z := analyticAt_const.sub analyticAt_id
  have hc : AnalyticAt ℂ chart z := analyticAt_const.div h (disk_ne hz)
  have hx := chart_halfplane hz
  exact (h.pow 3).mul (((A.gap_hol hx).comp hc).sub ((B.gap_hol hx).comp hc))

theorem LogData.gap_bound (A : LogData f) {w : ℂ} (hw : 1 < w.re) :
    ‖gap A.L w‖ ≤ 594 * A.C * ‖w‖ ^ 3 := by
  have h₇ := A.bound (7*w) (by norm_num; linarith)
  have h₅ := A.bound (5*w) (by norm_num; linarith)
  rw [norm_mul] at h₇ h₅
  norm_num at h₇ h₅
  unfold gap
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith [A.bound w hw]

theorem bounded_test (A : LogData f) (B : LogData g)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖diskTest A.L B.L z‖ ≤ 4752 * (A.C + B.C) := by
  have h := chart_halfplane hz
  have hn := norm_ne_zero_iff.mpr (disk_ne hz)
  rw [diskTest, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (A.gap_bound h) (B.gap_bound h)))
    (by positivity)).trans ?_
  rw [chart, norm_div]
  norm_num
  apply le_of_eq
  field_simp
  ring

theorem cross_from_samples (hf : Entire f) (hg : Entire g) (A : LogData f) (B : LogData g)
    {x : ℕ → ℝ} (hi : Function.Injective x) (hx : Tendsto x atTop atTop)
    (hd : ¬ Summable (fun i => (x i)⁻¹))
    (he : ∀ᶠ i in atTop, triangle f (x i) = triangle g (x i)) :
    cross f g = cross g f := by
  have hzero : ∀ᶠ i in atTop, diskTest A.L B.L (node (x i)) = 0 := by
    filter_upwards [hx.eventually (eventually_gt_atTop 1), he] with i hh he'
    exact (test_iff A B hh).mpr he'
  apply cross_identity hf hg
  · intro t ht hu
    have hp : 0 < t := by linarith
    have ha : 0 ≤ 1 - 2 * t⁻¹ := by
      rw [← div_eq_mul_inv, sub_nonneg, div_le_iff₀ hp]
      linarith
    have hb : 1 - 2 * t⁻¹ < 1/2 := by
      rw [← div_eq_mul_inv, sub_lt_comm, lt_div_iff₀ hp]
      linarith
    exact (test_iff A B (by linarith : 1 < t)).mp
      (disk_vanish (hol_test A B) (bounded_test A B) hi hx hd hzero ha hb)
  · intro t ht _
    have hp : 1 < ((5:ℂ)*t).re := by norm_num; linarith
    rw [← A.repr _ hp, ← B.repr _ hp]
    exact ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩

/-- Divergent-reciprocal sampling for functions with the indicated analytic
representation. The multiplicative equality is required only on a tail. -/
theorem sampling_unique (hf : Entire f) (hg : Entire g) (A : LogData f) (B : LogData g)
    (hp : f 0 ≠ 0) (hq : g 0 ≠ 0) (hpf : Paired f) (hpg : Paired g)
    (hf₀ : f (1/2) = 1/2) (hg₀ : g (1/2) = 1/2)
    {x : ℕ → ℝ} (hi : Function.Injective x) (hx : Tendsto x atTop atTop)
    (hd : ¬ Summable (fun i => (x i)⁻¹))
    (he : ∀ᶠ i in atTop, triangle f (x i) = triangle g (x i)) : f = g :=
  paired_unique hf hg hp hq hpf hpg hf₀ hg₀ (cross_from_samples hf hg A B hi hx hd he)

#print axioms disk_ne
#print axioms chart_halfplane
#print axioms chart_node
#print axioms LogData.gap_ray
#print axioms test_iff
#print axioms LogData.gap_hol
#print axioms hol_test
#print axioms LogData.gap_bound
#print axioms bounded_test
#print axioms cross_from_samples
#print axioms sampling_unique
end SparseTriangle
end

