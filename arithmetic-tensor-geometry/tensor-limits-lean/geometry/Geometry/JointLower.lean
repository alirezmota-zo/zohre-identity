import Geometry.Prediction
import Geometry.UniformTail
import Geometry.JointScale

/-! Simultaneous prediction lower bound of Theorem 10.1.
All binary shapes, all even moduli, all integral budgets and all
positive real advantages share the same exceptional set. -/
namespace TensorLimits.Prediction
noncomputable section
open TensorLimits.Shapes TensorLimits.Records TensorLimits.Depth
open TensorLimits.GraphCount TensorLimits.Charge TensorLimits.Rounding
open TensorLimits.Entropy TensorLimits.Tails
open Finset
open scoped Classical
variable {n s : ℕ}

theorem scale_of_weight (hn : 2 ≤ n) (hs : 0 < s) (b r : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (hw : m ≤ 80 * (weight n s b r:ℝ)) :
    scaleJ n (min b r) r m ≤ 640*s := by
  have hl : (wireBits n s:ℝ) ≤ lg (n+s)+1 := by
    have h := log_le (show 0 < n+s by omega)
    push_cast at h
    unfold wireBits
    push_cast
    linarith
  have hj : (bits r:ℝ) ≤ lg (2+r)+1 := by
    have h := log_le (show 0 < r+1 by omega)
    push_cast at h
    have hu := lg_mono (by positivity : (0:ℝ)<r+1) (show (r:ℝ)+1 ≤ 2+r by linarith)
    rw [bits,if_neg (by omega),Int.toNat_natCast,Nat.cast_add,Nat.cast_one]
    linarith
  unfold weight head at hw
  push_cast at hw
  rw [← Nat.cast_min b r] at hw
  have hs' : (0:ℝ) ≤ s := by positivity
  apply lower_J hn hs hm
  · apply hw.trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hl hs') (min_le_right _ _)) (by norm_num)
  · apply hw.trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hl hs')
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (min_le_left _ _) _) hs'))) (by norm_num)
  · apply hw.trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hl hs')
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left
          (add_le_add_right ((min_le_right _ _).trans hj) _) hs'))) (by norm_num)

def numMatches (T : Input n → Bool) (Z : Input n → ℚ) (w : ℤ) (K : ℚ) :=
  (univ.filter fun a => Reads (Z a) (T a) w K).card

/-- A circuit of exactly s gates. Unreadable positions contribute no hits.
Input slots are masks and every constant occurrence is a rational leaf. -/
def succeeds (T : Input n → Bool) (s b r : ℕ) (η : ℝ) (w : ℤ) (K : ℚ) :=
  ∃ (hs : 0 < s) (C : Shape n s) (hl : Legal C hs) (x : Port s → ℚ)
      (f : Input n → Fin (5*s) → ℚ),
    AtDepth (graph C hs) (coeff C) x r ∧
    (∀ a, Circuit (dag C hs hl) (masked (coeff C) (mask C) a) x (f a)) ∧
    (∀ a, Grid b (f a (graph C hs).root)) ∧
    (1/2+η) * 2^n ≤ (numMatches T (fun a => f a (graph C hs).root) w K:ℝ)

theorem lift_success {T : Input n → Bool} {b r : ℕ} {η : ℝ} {w : ℤ} {K : ℚ}
    (hw : w % 2 = 0) (hk : 2 < K) (h : succeeds T s b r η w K) :
    0 < s ∧ ∃ F ∈ predictions n (weight n s b r),
      (1/2+η) * Fintype.card (Input n) ≤ (hits F T:ℝ) := by
  obtain ⟨hs,C,hl,x,f,hr,hc,hg,ha⟩ := h
  obtain ⟨F,hF,hq⟩ := covers (dag C hs hl) (coeff C) (mask C) b r x hr f hc hg
  refine ⟨hs,F,?_,?_⟩
  · have ht : s ≤ weight n s b r := (size_le n s).trans (Nat.le_add_right _ _)
    refine ⟨s,mem_range.mpr (by omega),?_⟩
    rw [bySize,dif_pos hs]
    refine ⟨C,b,r,le_rfl,?_⟩
    rwa [listed,dif_pos hl]
  · have he : Fintype.card (Input n) = 2^n := by simp [Input]
    rw [he,Nat.cast_pow,Nat.cast_ofNat]
    apply ha.trans
    apply Nat.cast_le.mpr
    unfold numMatches hits
    apply card_le_card
    intro a hv
    exact mem_filter.mpr ⟨mem_univ _,(hq a _ _ _ hw hk (mem_filter.mp hv).2).symm⟩

theorem theorem_10_1_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, ∀ (s b r : ℕ) (η : ℝ) (w : ℤ) (K : ℚ), 0 < η → η ≤ 1/2 →
        w % 2 = 0 → 2 < K → succeeds T s b r η w K →
        scaleJ n (min b r) r (η^2 * 2^n) ≤ 640*s := by
  have hD : Fintype.card (Input n) = 2^n := by simp [Input]
  obtain ⟨bad,hb,ht⟩ := UniformTail.all_levels (predictions n) (n.log2+1) 77
    (by rw [hD]; positivity) (prediction_count n)
  refine ⟨bad,?_,?_⟩
  · rw [hD] at hb
    exact (Nat.mul_le_mul_left _ (show n+1 ≤ 2^(n.log2+1) from Nat.lt_log2_self)).trans hb
  intro T hT s b r η w K hη hhalf hw hk h
  obtain ⟨hs,F,hF,hA⟩ := lift_success hw hk h
  have hh : n.log2+1 ≤ weight n s b r := (floor_le n s hs).trans (Nat.le_add_right _ _)
  have hm := ht T hT _ hh (by omega) _ hF η hη.le hhalf hA
  rw [hD,Nat.cast_pow,Nat.cast_ofNat] at hm
  exact scale_of_weight hn hs b r (by positivity) (by norm_num at hm; exact hm.le)
end
end TensorLimits.Prediction
