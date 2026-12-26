import RareSets

/-! Consequences of the quantitative exceptional-count hypothesis. -/
noncomputable section
namespace BernoulliTests
open Filter Asymptotics Topology
open scoped Classical

def hits (S : Set ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter fun m => m ∈ S

/-- Bound at natural cutoffs, counting m strictly below the cutoff. -/
def Rare (S : Set ℕ) : Prop := ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
  ∀ᶠ x : ℕ in atTop, ((hits S x).card : ℝ) ≤
    C * x * Real.exp (-(Real.log x ^ η))

theorem decay {η : ℝ} (he : 0 < η) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-(t^η)) ≤ (t^2)⁻¹ := by
  filter_upwards [(isLittleO_log_rpow_atTop he).bound (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop (1:ℝ)] with t h ht
  have ht' : 0 < t := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.log_pos ht),
    abs_of_pos (Real.rpow_pos_of_pos ht' η)] at h
  rw [Real.exp_neg]

  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [←Real.log_le_iff_le_exp (by positivity : (0:ℝ)<t^2),Real.log_pow]
  push_cast
  linarith

theorem Rare.rate {S : Set ℕ} (h : Rare S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ((hits S x).card:ℝ) ≤ C * x * (Real.log x ^ 2)⁻¹ := by
  obtain ⟨C,η,hc,he,h⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [h, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (decay he)] with x hx h'
  exact hx.trans (mul_le_mul_of_nonneg_left h' (by positivity))

def block (S : Set ℕ) (k : ℕ) :=
  (hits S (2^(k+1))).filter fun m => 2^k ≤ m


theorem block_sum (S : Set ℕ) (k : ℕ) :
    (∑' m, wt (↑(block S k)) m) ≤ ((hits S (2^(k+1))).card : ℝ) * ((2:ℝ)^k)⁻¹ := by
  rw [tsum_eq_sum (s := block S k) (fun m hm => by simp [wt,hm])]
  calc
    _ ≤ ∑ _m ∈ block S k, ((2:ℝ)^k)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      have le : 2^k ≤ m := (Finset.mem_filter.mp hm).2
      have hp : 0 < m := lt_of_lt_of_le (by positivity) le
      simp only [wt,Finset.mem_coe,hm,ite_true]
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      exact_mod_cast le
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

theorem Rare.thin {S : Set ℕ} (h : Rare S) : Thin S := by
  obtain ⟨C,hc,hq⟩ := h.rate
  let g := fun k => wt (↑(block S k))
  have hs : ∀ k, Summable (g k) := fun k =>
    summable_of_ne_finset_zero (s:=block S k) (fun m hm => by simp [g,wt,hm])
  have gp : ∀ k m, 0 ≤ g k m := fun _ => wt_nonneg _
  apply thin_cover gp hs
  · have p : Summable (fun k : ℕ => (((k+1:ℕ):ℝ)^2)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
    apply sum_comparison (p.mul_left (2*C/(Real.log 2)^2)) (fun k => tsum_nonneg (gp k))
    have ht : Tendsto (fun k : ℕ => 2^(k+1) : ℕ → ℕ) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
        (tendsto_add_atTop_nat 1)
    filter_upwards [ht.eventually hq] with k hk
    apply le_trans (block_sum S k)
    apply le_trans (mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ ((2:ℝ)^k)⁻¹))
    push_cast
    rw [Real.log_pow,pow_succ]
    push_cast
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply le_of_eq
    field_simp

  · intro m hm
    by_cases h0 : m = 0
    · exact ⟨0,by simp [g,wt,h0]⟩
    let k := Nat.log 2 m
    have hmem : m ∈ block S k := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_pow_succ_log_self (by decide) m),hm⟩,
        Nat.pow_log_le_self 2 h0⟩
    exact ⟨k,by simp [g,wt,hm,hmem]⟩

#print axioms decay
#print axioms Rare.rate
#print axioms block_sum
#print axioms Rare.thin
end BernoulliTests
end
