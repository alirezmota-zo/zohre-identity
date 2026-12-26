import TriangleJensen

/-!
# Triangle identities and analytic multiplicities
Here f(z) denotes the manuscript's F(iz). After analytic continuation one can
propagate equality of orders outwards, avoiding a logarithm at the origin.
Formal development assisted by OpenAI Codex.
-/

noncomputable section
namespace SparseTriangle
open Filter Metric Set Topology

def triangle (f : ℂ → ℂ) (z : ℂ) : ℂ := f z * f (7*z) / f (5*z) ^ 2

def dilate (f : ℂ → ℂ) (a : ℂ) := f ∘ fun z => a*z

def cross (f g : ℂ → ℂ) := f * dilate f 7 * (dilate g 5)^2

def Entire (f : ℂ → ℂ) := AnalyticOnNhd ℂ f univ

theorem entire_dilate {f : ℂ → ℂ} (h : Entire f) (a : ℂ) : Entire (dilate f a) :=
  fun _ _ => (h _ (mem_univ _)).comp (analyticAt_const.mul analyticAt_id)

theorem entire_cross {f g : ℂ → ℂ} (hf : Entire f) (hg : Entire g) :
    Entire (cross f g) :=
  fun z h => ((hf z h).mul (entire_dilate hf 7 z h)).mul ((entire_dilate hg 5 z h).pow 2)

/-- Equality on a real interval is enough for the global cross identity. -/
theorem cross_identity {f g : ℂ → ℂ} (hf : Entire f) (hg : Entire g)
    (h : ∀ x : ℝ, 2 < x → x < 4 → triangle f x = triangle g x)
    (hne : ∀ x : ℝ, 2 < x → x < 4 → f (5*x) ≠ 0 ∧ g (5*x) ≠ 0) :
    cross f g = cross g f := by
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := (2 : ℂ))
    (entire_cross hf hg) (entire_cross hg hf)
  apply (mem_closure_ne_iff_frequently_within (s := {z | cross f g z = cross g f z})).mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min 1 (ε / 2)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hte : t ≤ ε/2 := min_le_right _ _
  have hx : 2 < 2+t := by linarith
  have hx' : 2+t < 4 := by linarith
  refine ⟨↑(2+t), ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨hp,hq⟩ := hne (2+t) hx hx'
    exact (div_eq_div_iff (pow_ne_zero 2 hp) (pow_ne_zero 2 hq)).mp (h (2+t) hx hx')
  · change ((2+t : ℝ) : ℂ) ≠ 2
    exact_mod_cast hx.ne'
  · rw [dist_eq_norm', Complex.ofReal_add, Complex.ofReal_ofNat, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    linarith

theorem finite_order {f : ℂ → ℂ} (hf : Entire f) (hp : f 0 ≠ 0) (z : ℂ) :
    analyticOrderAt f z ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf isPreconnected_univ
    (mem_univ 0) (mem_univ z) (by rw [(hf 0 (mem_univ _)).analyticOrderAt_eq_zero.mpr hp]; simp)

theorem dilated_order (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    analyticOrderAt (dilate f a) z = analyticOrderAt f (a*z) := by
  apply analyticOrderAt_comp_of_deriv_ne_zero
  · exact analyticAt_const.mul analyticAt_id
  · rw [((hasDerivAt_id' z).const_mul a).deriv, mul_one]
    exact ha

theorem cross_order {f g : ℂ → ℂ} (hf : Entire f) (hg : Entire g) (z : ℂ) :
    analyticOrderAt (cross f g) z =
      analyticOrderAt f z + analyticOrderAt f (7*z) + 2 • analyticOrderAt g (5*z) := by
  have ha := hf z (mem_univ _)
  have hb := entire_dilate hf 7 z (mem_univ _)
  have hd := entire_dilate hg 5 z (mem_univ _)
  rw [cross, analyticOrderAt_mul (ha.mul hb) (hd.pow 2), analyticOrderAt_mul ha hb,
    analyticOrderAt_pow hd, dilated_order f (by norm_num : (7 : ℂ) ≠ 0),
    dilated_order g (by norm_num : (5 : ℂ) ≠ 0)]

theorem propagate {f g : ℂ → ℂ} (hf : Entire f) (hg : Entire g)
    (hp : f 0 ≠ 0) (hq : g 0 ≠ 0) (h : cross f g = cross g f)
    {z : ℂ} (hz : analyticOrderAt f z = analyticOrderAt g z)
    (hw : analyticOrderAt f (5*z) = analyticOrderAt g (5*z)) :
    analyticOrderAt f (7*z) = analyticOrderAt g (7*z) := by
  have hr := congrArg (fun F => analyticOrderAt F z) h
  change analyticOrderAt (cross f g) z = analyticOrderAt (cross g f) z at hr
  rw [cross_order hf hg, cross_order hg hf, hz, hw] at hr
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp (finite_order hg hq z)
  obtain ⟨b,hb⟩ := ENat.ne_top_iff_exists.mp (finite_order hg hq (5*z))
  obtain ⟨c,hc⟩ := ENat.ne_top_iff_exists.mp (finite_order hf hp (7*z))
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_order hg hq (7*z))
  rw [← ha, ← hb, ← hc, ← hd, two_smul, ← ENat.natCast_add, ← ENat.natCast_add,
    ← ENat.natCast_add, ← ENat.natCast_add, ← ENat.natCast_add] at hr
  rw [← hc, ← hd]
  have he : a+c+(b+b) = a+d+(b+b) := by exact_mod_cast hr
  exact congrArg (Nat.cast : ℕ → ℕ∞) (Nat.add_left_cancel (Nat.add_right_cancel he))

/-- Starting in a zero-free neighborhood of zero, grow the known disk by
7/5 at every step. This argument needs no parity or growth assumptions. -/
theorem same_divisor {f g : ℂ → ℂ} (hf : Entire f) (hg : Entire g)
    (hp : f 0 ≠ 0) (hq : g 0 ≠ 0) (h : cross f g = cross g f) :
    ∀ z, analyticOrderAt f z = analyticOrderAt g z := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp
    (((hf 0 (mem_univ _)).continuousAt.eventually_ne hp).and
      ((hg 0 (mem_univ _)).continuousAt.eventually_ne hq))
  have grow (n : ℕ) (z : ℂ) (hz : ‖z‖ < (7/5 : ℝ)^n * r) :
      analyticOrderAt f z = analyticOrderAt g z := by
    induction n generalizing z with
    | zero =>
      obtain ⟨ha,hb⟩ := hr' (y := z) (by simpa using hz)
      rw [(hf z (mem_univ _)).analyticOrderAt_eq_zero.mpr ha,
        (hg z (mem_univ _)).analyticOrderAt_eq_zero.mpr hb]
    | succ n ih =>
      rw [pow_succ] at hz
      have hw : ‖z/7‖ < (7/5 : ℝ)^n*r := by
        rw [norm_div]
        norm_num
        linarith [show 0 < (7/5 : ℝ)^n*r by positivity]
      have hv : ‖5*(z/7)‖ < (7/5 : ℝ)^n*r := by
        rw [norm_mul, norm_div]
        norm_num
        linarith
      have hh := propagate hf hg hp hq h (ih _ hw) (ih _ hv)
      rwa [show 7 * (z / 7) = z by ring] at hh
  intro z
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖z‖/r) (by norm_num : (1 : ℝ) < 7/5)
  exact grow n z ((div_lt_iff₀ hr).mp hn)

/-- One representative of each pair of nonzero opposite points. -/
abbrev Half := {w : ℂ // 0 < w.re ∨ (w.re = 0 ∧ 0 < w.im)}

/-- The paired Hadamard representation is an external input. The exponent
comes from the actual analytic order of the function at each representative. -/
def Paired (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, HasProd (fun w : Half =>
    (1 - z^2 / (w.val)^2) ^ analyticOrderNatAt f w.val) (f z / f 0)

theorem paired_unique {f g : ℂ → ℂ} (hf : Entire f) (hg : Entire g)
    (hp : f 0 ≠ 0) (hq : g 0 ≠ 0)
    (hpf : Paired f) (hpg : Paired g)
    (hf₀ : f (1/2) = 1/2) (hg₀ : g (1/2) = 1/2)
    (h : cross f g = cross g f) : f = g := by
  have ho := same_divisor hf hg hp hq h
  have he (z : ℂ) : f z / f 0 = g z / g 0 := by
    have he' := hpf z
    simp only [analyticOrderNatAt, ho] at he'
    exact he'.unique (hpg z)
  have h0 := (div_eq_div_iff hp hq).mp (he (1/2))
  rw [hf₀,hg₀] at h0
  have hh := mul_left_cancel₀ (by norm_num : (1:ℂ)/2 ≠ 0) h0
  funext z
  have hz := (div_eq_div_iff hp hq).mp (he z)
  rw [hh] at hz
  exact mul_right_cancel₀ hp hz

#print axioms entire_dilate
#print axioms entire_cross
#print axioms cross_identity
#print axioms finite_order
#print axioms dilated_order
#print axioms cross_order
#print axioms propagate
#print axioms same_divisor
#print axioms paired_unique
end SparseTriangle
end

