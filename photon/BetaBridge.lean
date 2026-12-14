import FullProduct
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.Analytic.Order

/-!
The conductor-four specialization. No axiom or placeholder is used.
We characterize beta independently by an entire function and its
absolutely convergent alternating series. Indices keep analytic orders.
-/
noncomputable section
namespace Zohre.Beta
open Filter Topology Real
set_option maxHeartbeats 2000000

def χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
def term (s : ℂ) (k : ℕ) : ℂ := (-1:ℂ)^k / ((↑(2*k+1) : ℂ)^s)
def IsBeta (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → HasSum (term s) (F s)

lemma even (k : ℕ) : χ (↑(2*k)) = 0 := by
  simp only [χ, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four,
    show 2*k%2=0 by omega, ite_true, map_zero]

lemma odd (k : ℕ) : χ (↑(2*k+1)) = (-1:ℂ)^k := by
  rw [χ, MulChar.ringHomComp_apply, ZMod.χ₄_eq_neg_one_pow (by omega),
    show (2*k+1)/2=k by omega, map_pow, map_neg, map_one]

lemma nonprincipal : χ ≠ 1 := by
  intro e
  have h := odd 1
  rw [e, MulChar.one_apply (by decide), pow_one] at h
  norm_num at h

theorem mathlib_beta : IsBeta (DirichletCharacter.LFunction χ) := by
  refine ⟨DirichletCharacter.differentiable_LFunction nonprincipal, ?_⟩
  intro s hs
  let f := LSeries.term (fun n : ℕ => χ n) s
  have summ : Summable f := ZMod.LSeriesSummable_of_one_lt_re χ hs
  have e : (fun n : ℕ => f (2*n)) = fun _ => 0 := by
    funext k
    simp only [f, LSeries.term, even, zero_div, ite_self]
  have o : (fun n : ℕ => f (2*n+1)) = term s := by
    funext k
    rw [show f (2*k+1) = χ (↑(2*k+1)) / ((↑(2*k+1) : ℂ)^s) from
      LSeries.term_of_ne_zero (by omega) _ _, odd]
    rfl
  have he : Summable (fun n : ℕ => f (2*n)) := by rw [e]; exact summable_zero
  have ho : Summable (fun n : ℕ => f (2*n+1)) := summ.comp_injective (by
    intro i j hij; change 2*i+1 = 2*j+1 at hij; omega)
  have h := tsum_even_add_odd he ho
  rw [e, tsum_zero, zero_add, o] at h
  rw [o] at ho
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact ho.hasSum_iff.mpr h

theorem identify {F : ℂ → ℂ} (h : IsBeta F) :
    F = DirichletCharacter.LFunction χ := by
  refine (Complex.analyticOnNhd_univ_iff_differentiable.mpr h.1).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr mathlib_beta.1) (z₀ := 2) ?_
  have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by
    change 1 < (2:ℂ).re; norm_num)] with s hs
  exact (h.2 s hs).unique (mathlib_beta.2 s hs)

def Occ (F : ℂ → ℂ) := Σ s : {s : ℂ // 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ F s = 0},
  Fin (analyticOrderNatAt F s.val)
def point (F : ℂ → ℂ) (i : Occ F) : ℂ := i.1.val

theorem multiplicities {F : ℂ → ℂ} (h : IsBeta F) :
    ∃ e : Occ F ≃ Occ (DirichletCharacter.LFunction χ),
      ∀ i, point F i = point (DirichletCharacter.LFunction χ) (e i) := by
  rw [identify h]
  exact ⟨Equiv.refl _, fun _ => rfl⟩

def arg (z : ℂ) := (z+1)/2
def normBase : ℂ := 4/(π:ℂ)
def normalizer (z : ℂ) := normBase ^ arg z * Complex.Gamma (arg z)

lemma base_ok : normBase ≠ 0 := by
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact div_ne_zero (by norm_num) h

lemma arg_pos {s : ℂ} (hs : 0 < s.re) : 0 < (arg s).re := by
  simp only [arg, Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
  positivity

lemma normalizer_regular {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ normalizer s ∧ normalizer s ≠ 0 := by
  refine ⟨?_, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl base_ok))
    (Complex.Gamma_ne_zero_of_re_pos (arg_pos hs))⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds hs] with z hz
  have dh : DifferentiableAt ℂ arg z :=
    (((hasDerivAt_id' z).differentiableAt.add_const (1:ℂ)).div_const _)
  exact (dh.const_cpow (Or.inl base_ok)).mul
    ((Complex.hasDerivAt_Gamma_of_re_pos (arg_pos hz)).differentiableAt.comp z dh)

theorem completed_zeros {F : ℂ → ℂ} (hf : IsBeta F) {s : ℂ} (hs : 0 < s.re) :
    ((normalizer * F) s = 0 ↔ DirichletCharacter.LFunction χ s = 0) ∧
    analyticOrderNatAt (normalizer * F) s =
    analyticOrderNatAt (DirichletCharacter.LFunction χ) s := by
  obtain ⟨ha,hne⟩ := normalizer_regular hs
  have hF := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf.1) s (Set.mem_univ _)
  have h0 := analyticOrderAt_eq_zero.mpr (Or.inr hne)
  constructor
  · rw [Pi.mul_apply, mul_eq_zero, or_iff_right hne, identify hf]
  · unfold analyticOrderNatAt
    rw [analyticOrderAt_mul ha hF, h0, zero_add, identify hf]

def AllDirichlet : Prop :=
  ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2

def Line : Prop := ∀ (F : ℂ → ℂ), IsBeta F → ∀ s : ℂ,
  0 < s.re → s.re < 1 → F s = 0 → s.re = 1/2

theorem specialize (h : AllDirichlet) : Line := by
  intro F hf s hs ht hz
  rw [identify hf] at hz
  exact h 4 χ s hs ht hz

def TemperatureProduct : Prop :=
  ∀ (F : ℂ → ℂ), IsBeta F →
  ∀ (k G θ γ b : ℝ), 0 < G → 0 < θ →
    HasSum rad (2*π^2*G/3) → HasSum ang (π^4*θ^8/60) →
    (∀ i, 3/2 ≤ (point F i).im) →
    HasProd (fun i => 1 + 2/q (point F i)) (↑(4*G/π) : ℂ) →
    HasSum (fun i => (q (point F i))⁻¹) (b : ℂ) →
    b = γ/2 + log (4/π)/2 - 4*log θ →
    quantity k = exp γ * P (point F)

theorem heights (h : Line) : TemperatureProduct := by
  intro F hf k G θ γ b hg hθ hr ha ht hp hd hb
  apply photon_projected k hg hθ hr ha ht _ hp hd hb
  · exact fun i => h F hf (point F i) i.1.property.1 i.1.property.2.1 i.1.property.2.2.2
  · exact fun i => ⟨i.1.property.1.le, i.1.property.2.1.le⟩

def Result : Prop :=
  IsBeta (DirichletCharacter.LFunction χ) ∧
  (∀ F : ℂ → ℂ, IsBeta F → F = DirichletCharacter.LFunction χ) ∧
  (∀ F : ℂ → ℂ, IsBeta F → ∃ e : Occ F ≃ Occ (DirichletCharacter.LFunction χ),
    ∀ i, point F i = point (DirichletCharacter.LFunction χ) (e i)) ∧
  (∀ F : ℂ → ℂ, IsBeta F → ∀ s : ℂ, 0 < s.re →
    ((normalizer * F) s = 0 ↔ DirichletCharacter.LFunction χ s = 0) ∧
    analyticOrderNatAt (normalizer * F) s =
    analyticOrderNatAt (DirichletCharacter.LFunction χ) s) ∧
  Line ∧ TemperatureProduct

theorem reduce (h : AllDirichlet) : Result :=
  ⟨mathlib_beta, fun _ hf => identify hf, fun _ hf => multiplicities hf,
   fun _ hf _ hs => completed_zeros hf hs, specialize h, heights (specialize h)⟩
end Zohre.Beta
#print axioms Zohre.Beta.mathlib_beta
#print axioms Zohre.Beta.identify
#print axioms Zohre.Beta.multiplicities
#print axioms Zohre.Beta.completed_zeros
#print axioms Zohre.Beta.specialize
#print axioms Zohre.Beta.heights
#print axioms Zohre.Beta.reduce
#check Zohre.Beta.reduce
