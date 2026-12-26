import ConvexCap
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The two-ordinate argument after analytic normalization and the
certified scalar comparisons. The indexing starts at zero. -/
set_option autoImplicit false
noncomputable section
namespace TwoOrdinates

theorem cap {ι : Type*} {b Y : ℝ} {y : ι → ℝ} {φ : ℝ → ℝ}
    (hs : HasSum y Y) (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, y i ≤ b)
    (hl : b < Y) (hh : Y < 2*b) (h : ConvexOn ℝ (Set.Icc 0 b) φ)
    (hz : φ 0 = 0) (hn : ∀ t ∈ Set.Icc (0:ℝ) b, 0 ≤ φ t) :
    Summable (fun i => φ (y i)) ∧ ∑' i, φ (y i) ≤ φ b + φ (Y-b) := by
  have ht : Summable (fun i => φ (y i)) :=
    Summable.of_nonneg_of_le (fun i => hn _ ⟨hy i,hu i⟩)
      (fun i => chord h hz (hy i) (hu i) (by linarith) le_rfl)
      (hs.mul_left (φ b / b)).summable
  exact ⟨ht,cap_sum hs hy hu hl hh h hz ht.hasSum⟩

structure Test (γ : ℕ → ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t
  decreasing : AntitoneOn f (Set.Ioi 0)
  mass : HasSum (fun i => f (γ i)) 1

def Curve (h k : ℝ → ℝ) (U : ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, ConvexOn ℝ (Set.Icc 0 (k U)) φ ∧ φ 0 = 0 ∧
    MonotoneOn φ (Set.Icc 0 (k U)) ∧ ∀ t, U ≤ t → φ (k t) = h t

variable {γ : ℕ → ℝ} {h k : ℝ → ℝ} {Y P U V : ℝ}

theorem upper (hk : Test γ k) (hc : Curve h k U)
    (hU : 0 < U) (hV : U ≤ V)
    (z : ℕ → ℝ) (hm : Monotone z)
    (hs : HasSum (fun i => k (z i)) Y) (ht : HasSum (fun i => h (z i)) P)
    (hl : k U < Y) (hu : Y < 2*k U)
    (ha : Y < k U+k V) (hb : h U+h V < P) :
    z 0 < U := by
  by_contra! he
  obtain ⟨φ,cv,h0,mo,eq⟩ := hc
  have hz : ∀ i, U ≤ z i := fun i => he.trans (hm (Nat.zero_le _))
  have hy : ∀ i, 0 ≤ k (z i) := fun i => hk.nonneg _ (hU.trans_le (hz i))
  have hy' : ∀ i, k (z i) ≤ k U := fun i =>
    hk.decreasing hU (hU.trans_le (hz i)) (hz i)
  have hp : HasSum (fun i => φ (k (z i))) P := by
    convert ht using 1
    exact funext fun i => eq _ (hz i)
  have hv := cap_sum hs hy hy' hl hu cv h0 hp
  have hx : k V ≤ k U := hk.decreasing hU (hU.trans_le hV) hV
  have hw := mo (show Y-k U ∈ Set.Icc 0 (k U) from ⟨by linarith,by linarith⟩)
    (show k V ∈ Set.Icc 0 (k U) from ⟨hk.nonneg _ (hU.trans_le hV),hx⟩) (by linarith)
  rw [eq U le_rfl] at hv
  rw [eq V hV] at hw
  linarith

theorem lower {L : ℝ} {f : ℝ → ℝ} (hf : Test γ f) (hL : 0 < L)
    (z : ℕ → ℝ) (hz : ∀ i, 0 < z i) (hs : HasSum (fun i => f (z i)) Y)
    (ht : Y < f L) : L < z 0 := by
  by_contra! he
  have ha := (hs.summable.le_tsum 0 (fun i _ => hf.nonneg _ (hz i))).trans_eq hs.tsum_eq
  exact not_lt.mpr ((hf.decreasing (hz 0) hL he).trans ha) ht

theorem residual {f : ℝ → ℝ} (hf : Test γ f) :
    HasSum (fun i => f (γ (i+1))) (1-f (γ 0)) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hf.mass

/-- Numerical hypotheses are the strict signs in the two tables, after
discarding the certified slack. No simplicity assumption on the list. -/
theorem two_intervals {h₁ k₁ g₂ h₂ k₂ : ℝ → ℝ}
    (hp : ∀ i, 0 < γ i) (hm : Monotone γ)
    (hh₁ : Test γ h₁) (hk₁ : Test γ k₁)
    (hg₂ : Test γ g₂) (hh₂ : Test γ h₂) (hk₂ : Test γ k₂)
    (hc₁ : Curve h₁ k₁ 14.135) (hc₂ : Curve h₂ k₂ 21.15)
    (e₁ : 1 < h₁ 14.134) (e₂ : 1/2 < k₁ 14.135) (e₃ : k₁ 14.135 < 1)
    (e₄ : 1 < k₁ 14.135 + k₁ 20.70445) (e₅ : h₁ 14.135 + h₁ 20.70445 < 1)
    (f₁ : 1 - g₂ 14.135 < g₂ 20.88) (f₂ : k₂ 21.15 < 1 - k₂ 14.134)
    (f₃ : 1 - k₂ 14.135 < 2 * k₂ 21.15)
    (f₄ : 1 - k₂ 14.135 < k₂ 21.15 + k₂ 24.22413)
    (f₅ : h₂ 21.15 + h₂ 24.22413 < 1 - h₂ 14.134) :
    14.134 < γ 0 ∧ γ 0 < 14.135 ∧ 20.88 < γ 1 ∧ γ 1 < 21.15 ∧ γ 0 < γ 1 := by
  have ha := lower hh₁ (by norm_num : (0:ℝ) < 14.134) γ hp hh₁.mass e₁
  have hb := upper hk₁ hc₁ (by norm_num) (by norm_num : (14.135:ℝ) ≤ 20.70445)
    γ hm hk₁.mass hh₁.mass e₃ (by linarith) e₄ e₅
  have hg := hg₂.decreasing (hp 0) (by norm_num : (0:ℝ) < 14.135) hb.le
  have hc : 20.88 < γ 1 := lower hg₂ (by norm_num : (0:ℝ) < 20.88)
    (fun i => γ (i+1)) (fun i => hp _) (residual hg₂) (by linarith)
  have hk := hk₂.decreasing (by norm_num : (0:ℝ) < 14.134) (hp 0) ha.le
  have hk' := hk₂.decreasing (hp 0) (by norm_num : (0:ℝ) < 14.135) hb.le
  have hh := hh₂.decreasing (by norm_num : (0:ℝ) < 14.134) (hp 0) ha.le
  have hd : γ 1 < 21.15 := upper hk₂ hc₂ (by norm_num)
    (by norm_num : (21.15:ℝ) ≤ 24.22413)
    (fun i => γ (i+1)) (fun _ _ hij => hm (Nat.add_le_add_right hij 1))
    (residual hk₂) (residual hh₂) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨ha,hb,hc,hd,by linarith⟩

#print axioms cap
#print axioms upper
#print axioms lower
#print axioms residual
#print axioms two_intervals
end TwoOrdinates
