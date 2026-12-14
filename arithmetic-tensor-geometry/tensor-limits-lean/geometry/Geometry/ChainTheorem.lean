import Geometry.ChainReading

/-! # The shared squaring chain theorem

All targets use the same choice of budget for fixed size, modulus and
accuracy. The output grid and the approximation are imposed on the
same rational function of the input bits.
-/
namespace TensorLimits.WalshDecode
open Decode
noncomputable section

lemma SharedCost.enlarge {n r R : ℕ} {F : Bits n → ℤ} (h : SharedCost F r)
    (hr : r ≤ R) : SharedCost F R := by
  induction hr with
  | refl => exact h
  | step _ ih =>
    obtain ⟨L,hl,he,hf⟩ := ih
    refine ⟨_,hl.gate (.constant 0) (.constant 0),by simp [he],?_⟩
    exact hf.weaken (List.subset_cons_of_subset _ (List.Subset.refl _))

lemma SharedReading.enlarge {n b r B R : ℕ} {w : ℤ} {K : ℝ} {T : Bits n → ℤ}
    (h : SharedReading T w K b r) (hb : b ≤ B) (hr : r ≤ R) :
    SharedReading T w K B R := by
  obtain ⟨F,t,hc,ht,hread⟩ := h
  exact ⟨F,t,hc.enlarge hr,ht.trans hb,
    fun x => ⟨grid_lift _ (ht.trans hb), (hread x).2⟩⟩

/-- The same grid exponent and gate count work for every target. -/
theorem chain_uniform (w : ℤ) (K : ℝ) (hw : 2 ≤ w) (hk : 256 ≤ K) :
    ∀ n ≥ 200, ∀ T : Bits n → ℤ,
      SharedReading T w K ((2048*constantFactor w ⌈K⌉)*2^n*(firstLog n)^5) (1100*firstLog n) := by
  have hw' : 0 < w := by omega
  have hk' : 0 < K := by linarith
  have hp : 0 < ⌈K⌉ := Int.ceil_pos.mpr hk'
  intro n hn T
  obtain ⟨q,a,ha,hm,hm',hread⟩ := chain_table n hn w ⌈K⌉ hw' hp T
  obtain ⟨_,hb,hr⟩ := chain_bounds n a q hn ha hm hm' w ⌈K⌉ hw' hp
  exact (shared_real_reading hk' hread).enlarge hb hr

/-- Theorem 12.4 for arbitrary integer target tables. -/
theorem theorem_12_4 (w : ℤ) (K : ℝ) (hw : 2 ≤ w) (hk : 256 ≤ K) :
    ∃ C : ℕ, 0 < C ∧ ∀ n ≥ 200, ∀ T : Bits n → ℤ, ∃ b r,
      SharedReading T w K b r ∧ b ≤ C*2^n*(firstLog n)^5 ∧ r ≤ 1100*firstLog n := by
  refine ⟨2048*constantFactor w ⌈K⌉, by unfold constantFactor; positivity, ?_⟩
  intro n hn T
  exact ⟨_,_,chain_uniform w K hw hk n hn T,le_rfl,le_rfl⟩

end
end TensorLimits.WalshDecode
