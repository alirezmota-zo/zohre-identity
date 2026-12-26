import Specialization

/-! The infimum of feasible network budgets. The upper bound uses actual
feasible constructions at the rounded copy sizes. -/
namespace Discovery.Main
open Wires Transfer Interpolation Rate Alphabet ArithmeticBlock Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {edge : V → V → Prop} {price : V → V → ℝ} {τ D C : ℝ} {n k M b q : ℕ}

def costs (edge : V → V → Prop) (price : V → V → ℝ) (n M b q : ℕ) : Set ℝ :=
  {C | Nonempty (Feasible edge price n M b q C)}

def copyNetworks (edge : V → V → Prop) (price : V → V → ℝ)
    (n M b q : ℕ) (τ D : ℝ) : Prop :=
  ∀ (g : ℕ) (a : Fin g → ℕ), 0 < g → AverageFree (Fintype.card V - 1) a →
    (∀ z, a z < alphabet n (Fintype.card V) b q) →
    let r := ⌈(blockSize n M : ℝ) / g⌉₊
    ∃ C ∈ costs edge price n M b q, C ≤ τ * bits r + D * Real.sqrt (1 + bits r)

theorem feasible_lower (mat : MinorInput) (step : ContractionInput)
    (hk : 2 ≤ Fintype.card V) (opt : Grid.Optimum edge price τ)
    (hp : ∀ u v, 0 ≤ price u v) (hq : 1 ≤ q) (h : C ∈ costs edge price n M b q) :
    τ * max (Bound.threshold n M b q (Fintype.card V)) 0 ≤ C := by
  obtain ⟨H⟩ := h
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty (Fin H.m) := ⟨⟨0,H.pos⟩⟩
  obtain ⟨j,hj⟩ := finite_cost (n := n) (M := M) (matrix_input mat) step
    (finite_field_input H.Z) H.approx hk (Fintype.card_fin _) hq H.ws
    (by simpa only [Fintype.card_fin] using H.card) H.eqn opt hp H.support
  exact hj.trans (H.cap j)

theorem optimal_bounds (mat : MinorInput) (step : ContractionInput)
    (hk : 2 ≤ Fintype.card V) (opt : Grid.Optimum edge price τ)
    (hp : ∀ u v, 0 ≤ price u v) (hτ : 0 ≤ τ) (hD : 0 ≤ D) (hq : 1 ≤ q)
    (hM : 0 < M) (hc : copyNetworks edge price n M b q τ D) :
    τ * max (Bound.threshold n M b q (Fintype.card V)) 0 ≤ sInf (costs edge price n M b q) ∧
    sInf (costs edge price n M b q) ≤ target n M b q τ +
      loss (Fintype.card V) τ D * Real.sqrt ((n:ℝ)+1) := by
  have lower : ∀ C ∈ costs edge price n M b q,
      τ * max (Bound.threshold n M b q (Fintype.card V)) 0 ≤ C :=
    fun _ h => feasible_lower mat step hk opt hp hq h
  have hb : BddBelow (costs edge price n M b q) := ⟨_,fun {_} h => lower _ h⟩
  obtain ⟨g,a,hg,hf,hu,_⟩ := exists_large_code hk (positive_cap n (Fintype.card V) b q)
  obtain ⟨C,hC,_⟩ := hc g a hg hf hu
  refine ⟨le_csInf ⟨C,hC⟩ lower, upper_with_copying hk hq hM hD hτ rfl ?_⟩
  intro G A r hG hF hU hr
  obtain ⟨c,hm,hle⟩ := hc G A hG hF hU
  subst r
  exact (csInf_le hb hm).trans hle

theorem optimal_rate {M b q : ℕ → ℕ} {ρ σ : ℝ}
    (mat : MinorInput) (step : ContractionInput)
    (hk : 2 ≤ Fintype.card V) (opt : Grid.Optimum edge price τ)
    (hp : ∀ u v, 0 ≤ price u v) (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (hy : Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 σ))
    (data : ∀ᶠ n : ℕ in atTop, 1 ≤ q n ∧
      0 < M n ∧ copyNetworks edge price n (M n) (b n) (q n) τ D) :
    Tendsto (normalized fun n => sInf (costs edge price n (M n) (b n) (q n)))
      atTop (𝓝 (τ * max (1 - ρ - σ) 0)) := by
  apply network_rate (D := loss (Fintype.card V) τ D) (Fintype.card V) hm hy
  · filter_upwards [data] with n hn
    obtain ⟨hq,hM,hc⟩ := hn
    rw [sub_add_eq_sub_sub]
    exact (optimal_bounds mat step hk opt hp hτ hD hq hM hc).1
  · filter_upwards [data] with n hn
    obtain ⟨hq,hM,hc⟩ := hn
    exact (optimal_bounds mat step hk opt hp hτ hD hq hM hc).2

end
end Discovery.Main

#print axioms Discovery.Main.feasible_lower
#print axioms Discovery.Main.optimal_bounds
#print axioms Discovery.Main.optimal_rate
