import DyadicThin

/-! One exceptional set for both logarithmic limits, given the two analytic bounds. -/
noncomputable section
namespace BernoulliTests
open Filter Topology
open scoped Classical

def smallValues (D : ℕ → ℝ) (d ε : ℝ) : Set ℕ :=
  {m | 2 ≤ m ∧ D m < (m:ℝ)^(d-ε)}

structure Bounds (D : ℕ → ℝ) (d : ℝ) : Prop where
  upper : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, D m ≤ C * (m:ℝ)^d / Real.log m
  count : ∀ ε : ℝ, 0 < ε → Rare (smallValues D d ε)

def away (E : Set ℕ) : Filter ℕ := atTop ⊓ 𝓟 (Eᶜ)

theorem Thin.cofinal {E : Set ℕ} (h : Thin E) :
    ∀ n : ℕ, ∃ m, n ≤ m ∧ m ∉ E := by
  intro n
  by_contra! hc
  apply Real.not_summable_one_div_natCast
  apply sum_comparison h (fun m => by positivity)
  filter_upwards [eventually_ge_atTop n] with m hm
  simp [wt,hc m hm]

theorem Thin.away_neBot {E : Set ℕ} (h : Thin E) : (away E).NeBot := by
  change (atTop ⊓ 𝓟 {m : ℕ | m ∉ E}).NeBot
  rw [←frequently_iff_neBot]
  intro hh
  obtain ⟨n,hn⟩ := eventually_atTop.mp hh
  obtain ⟨m,hm,he⟩ := h.cofinal n
  exact hn m hm he

theorem Bounds.log_upper {D : ℕ → ℝ} {d : ℝ} (h : Bounds D d) :
    ∀ᶠ m : ℕ in atTop, D m ≤ (m:ℝ)^d := by
  obtain ⟨C,hc⟩ := h.upper
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hc,hlim.eventually (eventually_ge_atTop C),
    hlim.eventually (eventually_gt_atTop (0:ℝ))] with m hm hC hp
  change 0 < Real.log (m:ℝ) at hp
  apply hm.trans
  rw [div_le_iff₀ hp,mul_comm C]
  exact mul_le_mul_of_nonneg_left hC (by positivity)

theorem log_limit {D : ℕ → ℝ} {d : ℝ} {E : Set ℕ} (h : Bounds D d)
    (hE : ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, m ∈ smallValues D d (1/(k+1:ℝ)) → m ∈ E) :
    Tendsto (fun m : ℕ => Real.log (D m) / Real.log m) (away E) (𝓝 d) := by
  have hb : ∀ᶠ m in away E, m ∉ E :=
    (show ∀ᶠ m in 𝓟 (Eᶜ), m ∉ E from eventually_principal.mpr (fun _ hm => hm)).filter_mono
      inf_le_right
  have hl : ∀ k : ℕ, ∀ᶠ m in away E,
      d - 1/(k+1:ℝ) ≤ Real.log (D m) / Real.log m ∧ Real.log (D m) / Real.log m ≤ d := by
    intro k
    filter_upwards [hb,(hE k).filter_mono (show away E ≤ atTop from inf_le_left),
      h.log_upper.filter_mono (show away E ≤ atTop from inf_le_left),
      (eventually_ge_atTop 2).filter_mono (show away E ≤ atTop from inf_le_left)] with m hm hk hu hn
    have hm1 : 1 < (m:ℝ) := by exact_mod_cast hn
    have hp : 0 < (m:ℝ) := by linarith
    have hp' : 0 < Real.log m := Real.log_pos hm1
    have hlo : (m:ℝ)^(d-1/(k+1:ℝ)) ≤ D m :=
      le_of_not_gt fun hg => hm (hk ⟨hn,hg⟩)
    have hd := lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) hlo
    rw [le_div_iff₀ hp',div_le_iff₀ hp',←Real.log_rpow hp,←Real.log_rpow hp]
    exact ⟨Real.log_le_log (Real.rpow_pos_of_pos hp _) hlo,Real.log_le_log hd hu⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    filter_upwards [hl k] with m hm
    exact lt_of_lt_of_le (by linarith) hm.1
  · intro a ha
    filter_upwards [hl 0] with m hm
    exact hm.2.trans_lt ha


theorem typical_both {D F : ℕ → ℝ} {d : ℝ} (h : Bounds D d) (g : Bounds F d) :
    ∃ E : Set ℕ, Thin E ∧ (away E).NeBot ∧
      (∀ m : ℕ, 2 ≤ m → m ∉ E → 0 < D m ∧ 0 < F m) ∧
      Tendsto (fun m : ℕ => Real.log (D m) / Real.log m) (away E) (𝓝 d) ∧
      Tendsto (fun m : ℕ => Real.log (F m) / Real.log m) (away E) (𝓝 d) := by
  let S := fun k : ℕ => smallValues D d (1/(k+1:ℝ)) ∪ smallValues F d (1/(k+1:ℝ))
  have ht : ∀ k, Thin (S k) := fun k =>
    (h.count _ (by positivity)).thin.union (g.count _ (by positivity)).thin
  obtain ⟨T,hT,he⟩ := common_tail S ht
  let E := T ∪ S 0
  have hE : Thin E := hT.union (ht 0)
  refine ⟨E,hE,hE.away_neBot,?_,log_limit h ?_,log_limit g ?_⟩
  · intro m hm hn
    have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hpow := Real.rpow_pos_of_pos hp (d - 1/((0:ℕ)+1:ℝ))
    constructor
    · by_contra! hzero
      exact hn (Or.inr (Or.inl ⟨hm,hzero.trans_lt hpow⟩))
    · by_contra! hzero
      exact hn (Or.inr (Or.inr ⟨hm,hzero.trans_lt hpow⟩))
  · intro k
    filter_upwards [he k] with m hm
    exact fun h' => Or.inl (hm (Or.inl h'))
  · intro k
    filter_upwards [he k] with m hm
    exact fun h' => Or.inl (hm (Or.inr h'))

#print axioms Thin.cofinal
#print axioms Thin.away_neBot
#print axioms Bounds.log_upper
#print axioms log_limit
#print axioms typical_both
end BernoulliTests
end
