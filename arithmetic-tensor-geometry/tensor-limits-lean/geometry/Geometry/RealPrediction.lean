import Geometry.EffectiveParity
import Geometry.RealDigits

/-! Real tolerances in the simultaneous lower bound. -/
noncomputable section
namespace TensorLimits.RealPrediction
open TensorLimits.Shapes TensorLimits.Records TensorLimits.Depth
open TensorLimits.GraphCount TensorLimits.Prediction TensorLimits.RealDigits
open Finset
open scoped Classical
variable {n s b r : ℕ} {w : ℤ} {K η : ℝ} {T : Input n → Bool}

def success (T : Input n → Bool) (s b r : ℕ) (η : ℝ) (w : ℤ) (K : ℝ) : Prop :=
  ∃ (hs : 0 < s) (C : Shape n s) (hl : Legal C hs) (x : Port s → ℚ)
      (f : Input n → Fin (5*s) → ℚ) (A : Finset (Input n)),
    AtDepth (graph C hs) (coeff C) x r ∧
    (∀ a, Circuit (dag C hs hl) (masked (coeff C) (mask C) a) x (f a)) ∧
    (∀ a, Grid b (f a (graph C hs).root)) ∧
    (∀ a ∈ A, RealReads (f a (graph C hs).root) (T a) w K) ∧
    (1/2 + η) * 2^n ≤ (A.card:ℝ)

theorem reduce (hk : 256 ≤ K) (h : success T s b r η w K) :
    succeeds T s b r η w 256 := by
  obtain ⟨hs,C,hl,x,f,A,hr,hc,hg,ha,hm⟩ := h
  refine ⟨hs,C,hl,x,f,hr,hc,hg,hm.trans (Nat.cast_le.mpr ?_)⟩
  apply card_le_card
  intro a hA
  exact mem_filter.mpr ⟨mem_univ _,to_256 hk (ha a hA)⟩

theorem parity (b : ℕ) (hk : 256 ≤ K) (h : T ∈ classAt n s r) :
    success T s b r (1/2) 2 K := by
  have hk' : 0 < K := by linarith
  have hp : (0:ℚ) < ⌈K⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hk'
  obtain ⟨hs,C,hl,x,f,hr,hc,hg,ha⟩ := parity_succeeds b hp h
  unfold numMatches at ha
  refine ⟨hs,C,hl,x,f,_,hr,hc,hg,?_,ha⟩
  intro a hh
  exact of_ceil hk' (mem_filter.mp hh).2

theorem theorem_10_1_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, ∀ (s b r : ℕ) (η : ℝ) (w : ℤ) (K : ℝ),
        0 < η → η ≤ 1/2 → w%2 = 0 → 256 ≤ K → success T s b r η w K →
        scaleJ n (min b r) r (η^2 * 2^n) ≤ 640*s := by
  obtain ⟨bad,hb,h⟩ := Prediction.theorem_10_1_lower n hn
  exact ⟨bad,hb,fun T ht s b r η w _ hp he hw hk ha =>
    h T ht s b r η w 256 hp he hw (by norm_num) (reduce hk ha)⟩

theorem zero_iff (he : min b r = 0) (hk : 256 ≤ K) :
    success T s b r (1/2) 2 K ↔ T ∈ classAt n s r :=
  ⟨fun h => effective_zero he (by decide) (by norm_num : (2:ℚ)<256) (reduce hk h),
   parity b hk⟩

theorem integral_endpoint (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Set (Input n → Bool), bad.ncard ≤ 2^(3*(2^n)/4) ∧
      ∀ (T : Input n → Bool) (b r : ℕ) (K : ℝ), min b r = 0 → 256 ≤ K → ∃ s : ℕ,
        IsLeast {m | success T m b r (1/2) 2 K} s ∧
        s * Seeds.tradeoff n r ≤ 121 * 2^n ∧
        (T ∉ bad → 2^n ≤ 3600*s*Seeds.tradeoff n r) := by
  obtain ⟨bad,hb,h⟩ := theorem_9_5 n hn
  refine ⟨bad,hb,?_⟩
  intro T b r K he hk
  simp only [zero_iff he hk]
  exact h T r

end TensorLimits.RealPrediction
