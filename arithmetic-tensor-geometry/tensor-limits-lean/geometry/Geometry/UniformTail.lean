import Geometry.Tails

/-! A single exceptional set for every price and every real advantage.
The argument is stated for arbitrary classes admitting short encodings. -/
namespace TensorLimits.UniformTail
noncomputable section
open Finset Real TensorLimits.Tails
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A]

def rare (C : Set (A → Bool)) (t : ℕ) : Finset (A → Bool) :=
  univ.filter fun T => ∃ f ∈ C, ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1/2 ∧
    (t:ℝ) ≤ η^2*Fintype.card A ∧ (1/2+η)*Fintype.card A ≤ (hits f T:ℝ)

theorem rare_card (C : Set (A → Bool)) (L R t : ℕ) (hp : 0 < Fintype.card A)
    (hc : C.ncard ≤ 2^L) (h : L+R ≤ 2*t) :
    (rare C t).card * 2^R ≤ 2^Fintype.card A := by
  by_cases hn : (rare C t).Nonempty
  · let D := (Fintype.card A:ℝ)
    have hd : 0 < D := by unfold D; exact_mod_cast hp
    let a := Real.sqrt (t/D)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have ha' : a^2 * D = t := by
      rw [show a^2 = (t:ℝ)/D from Real.sq_sqrt (by positivity)]
      exact div_mul_cancel₀ _ hd.ne'
    have hl {η : ℝ} (he : 0 ≤ η) (hb : (t:ℝ) ≤ η^2*D) : a ≤ η := by
      apply le_of_sq_le_sq _ he
      apply le_of_mul_le_mul_right _ hd
      exact ha'.le.trans hb
    have hhalf : a ≤ 1/2 := by
      obtain ⟨T,hT⟩ := hn
      obtain ⟨_,_,η,hη,hh,ht,_⟩ := (mem_filter.mp hT).2
      exact (hl hη ht).trans hh
    have hs : rare C t ⊆ covered C.toFinset a := by
      intro T hT
      obtain ⟨f,hf,η,hη,hh,ht,hf'⟩ := (mem_filter.mp hT).2
      exact mem_covered.mpr ⟨f,Set.mem_toFinset.mpr hf,
        (mul_le_mul_of_nonneg_right (add_le_add_right (hl hη ht) _) hd.le).trans hf'⟩
    rw [Set.ncard_eq_toFinset_card'] at hc
    have hb : (L:ℝ)+R ≤ 2*a^2*Fintype.card A := by
      rw [mul_assoc,ha']
      exact_mod_cast h
    have hu := record_bound C.toFinset ha hhalf hc hb
    apply le_trans (Nat.mul_le_mul_right _ (card_le_card hs))
    exact_mod_cast hu
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Descending geometric union bound with no rounding in the exponents. -/
theorem union_from {β : Type} [DecidableEq β] (B : ℕ → Finset β) (N : ℕ)
    (hb : ∀ w, (B w).card * 2^(w+1) ≤ N) (a l : ℕ) :
    ((range l).biUnion fun i => B (a+i)).card * 2^a ≤ N := by
  induction l generalizing a with
  | zero => simp
  | succ l ih =>
    let C := (range l).biUnion fun i => B (a+1+i)
    have hs : ((range (l+1)).biUnion fun i => B (a+i)) ⊆ B a ∪ C := by
      intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      cases i with
      | zero => exact mem_union_left _ hx
      | succ i =>
        apply mem_union_right
        exact mem_biUnion.mpr ⟨i,mem_range.mpr (by have := mem_range.mp hi; omega),
          by rwa [show a+1+i = a+i.succ by omega]⟩
    apply le_trans (Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le _ _)))
    have h₁ := hb a
    have h₂ : C.card * 2^(a+1) ≤ N := ih (a+1)
    rw [pow_succ, ← mul_assoc] at h₁ h₂
    rw [Nat.add_mul]
    omega


theorem all_levels (C : ℕ → Set (A → Bool)) (a k : ℕ) (hp : 0 < Fintype.card A)
    (hc : ∀ w, (C w).ncard ≤ 2^(k*w)) :
    ∃ bad : Finset (A → Bool), bad.card * 2^a ≤ 2^Fintype.card A ∧
      ∀ T ∉ bad, ∀ w, a ≤ w → 0 < w → ∀ f ∈ C w, ∀ η : ℝ, 0 ≤ η → η ≤ 1/2 →
        (1/2+η)*Fintype.card A ≤ (hits f T:ℝ) →
        η^2*Fintype.card A < ((k:ℝ)+3)*w := by
  let B := fun w => rare (C w) ((k+2)*w+1)
  have hb (w : ℕ) : (B w).card * 2^(w+1) ≤ 2^Fintype.card A :=
    rare_card _ (k*w) (w+1) _ hp (hc w) (by rw [Nat.add_mul]; omega)
  refine ⟨_,union_from B _ hb a (Fintype.card A + 1),?_⟩
  intro T ht w ha hw f hf η hη he hh
  suffices h : η^2*Fintype.card A < (↑((k+2)*w+1 : ℕ):ℝ) by
    apply h.trans_le
    push_cast
    nlinarith [show (1:ℝ) ≤ w by exact_mod_cast hw]
  by_contra! h
  have hD : η^2 * Fintype.card A ≤ (Fintype.card A:ℝ) :=
    (mul_le_mul_of_nonneg_right (by nlinarith : η^2 ≤ 1) (by positivity)).trans (by simp)
  have hW : (k+2)*w+1 ≤ Fintype.card A := by exact_mod_cast (h.trans hD)
  rw [Nat.add_mul] at hW
  apply ht
  refine mem_biUnion.mpr ⟨w-a,mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le ha]
  exact mem_filter.mpr ⟨mem_univ _,f,hf,η,hη,he,h,hh⟩

end
end TensorLimits.UniformTail
