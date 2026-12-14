import Geometry.Shapes
import Geometry.Simultaneous

namespace TensorLimits.Shapes
open TensorLimits.Trade
open scoped Classical
noncomputable section

/-- One exceptional set works simultaneously for every gate count
and every nonnegative depth. Probability at most 2^(-2^n/4). -/
theorem theorem_9_5_lower (n : ℕ) (hn : 5 ≤ n) :
    ∃ bad : Set (Input n → Bool), bad.ncard ≤ 2^(3*(2^n)/4) ∧
      ∀ T ∉ bad, ∀ s r, T ∈ classAt n s r → 2^n ≤ 3600*s*Seeds.tradeoff n r := by
  refine ⟨exceptional (classAt n) n,?_,?_⟩
  · apply le_trans _ (exponential_exception hn)
    apply exceptional_card _ _ (fun s _ _ h => class_mono n s h)
    intro s r hs
    simpa only [price,mul_assoc] using count n s r (by omega) hs
  · intro T ht s r hr
    by_contra! h
    obtain ⟨hs,hc⟩ := short_price (by omega : 2 ≤ n) h
    exact ht ⟨s,Finset.mem_range.mpr (by omega),r,hc,hr⟩
end
end TensorLimits.Shapes
