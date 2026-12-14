import Discovery.Interpolation
import Discovery.Alphabet

/-!
# From the arithmetic and graph hypotheses to the two-budget law

This module records a conditional end-to-end theorem. Four inputs are exposed
in its type: the minor bounds, contraction data, algebraic specialization,
and the cost comparison obtained by realizing the exact-copy construction.
-/

namespace Discovery.Main
open Wires Transfer Interpolation Rate Alphabet ArithmeticBlock Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {edge : V → V → Prop} {price : V → V → ℝ} {τ D C : ℝ} {n k M b q : ℕ}

/-- A feasible sum of at most M wire networks with maximum charge at most C.
The approximation is to the unweighted diagonal. -/
structure Feasible (edge : V → V → Prop) (price : V → V → ℝ)
    (n M b q : ℕ) (C : ℝ) where
  m : ℕ
  pos : 0 < m
  card : m ≤ M
  Z : (V → Fin (2^n)) → ℚ
  approx : Approx Z b q
  unit : ∀ i, approx.weight i = 1
  ws : Fin m → Bound.Complete V (Fin (2^n)) ℂ
  eqn : ∀ x, ∑ j, tensor (ws j) x = (Z x : ℂ)
  support : ∀ j u v, ¬edge u v → (ws j).dim (u,v) = 1
  cap : ∀ j, Grid.cost price (Bound.caps (ws j)) ≤ C

/-- The unresolved comparison between cost C and the explicit construction
at the integer number of copies required by the given alphabet. -/
def CopyComparison (n k M b q : ℕ) (C τ D : ℝ) : Prop :=
  ∀ (g : ℕ) (a : Fin g → ℕ) (r : ℕ),
    0 < g → AverageFree (k-1) a → (∀ z, a z < alphabet n k b q) →
    r = ⌈(↑⌈(2:ℝ)^n / min (M:ℝ) ((2:ℝ)^n)⌉₊ : ℝ)/g⌉₊ →
    C ≤ τ * bits r + D * Real.sqrt (1+bits r)

def loss (k : ℕ) (τ D : ℝ) := τ * (alphabetLoss k + 2*sphereLoss k+2) + 2*D

def target (n M b q : ℕ) (τ : ℝ) : ℝ := τ * max ((n:ℝ)-bits M-discount b q) 0

theorem bounds (mat : MinorInput) (step : ContractionInput)
    (hk : 2 ≤ Fintype.card V) (opt : Grid.Optimum edge price τ)
    (hp : ∀ u v, 0 ≤ price u v) (hτ : 0 ≤ τ) (hD : 0 ≤ D) (hq : 1 ≤ q)
    (H : Feasible edge price n M b q C) (hs : Specialize H.Z)
    (hc : CopyComparison n (Fintype.card V) M b q C τ D) :
    τ * max (Bound.threshold n M b q (Fintype.card V)) 0 ≤ C ∧
    C ≤ target n M b q τ + loss (Fintype.card V) τ D * Real.sqrt ((n:ℝ)+1) := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty (Fin H.m) := ⟨⟨0,H.pos⟩⟩
  obtain ⟨j,hj⟩ := finite_cost (n := n) (M := M) (matrix_input mat) step
    (field_input hs) H.approx hk (Fintype.card_fin _) hq H.ws
    (by simpa only [Fintype.card_fin] using H.card) H.eqn opt hp H.support
  exact ⟨hj.trans (H.cap j), upper_with_copying hk hq (H.pos.trans_le H.card) hD hτ rfl hc⟩

/-- The asymptotic formula conditional on the four stated inputs. -/
theorem rate {M b q : ℕ → ℕ} {C : ℕ → ℝ} {ρ σ : ℝ}
    (mat : MinorInput) (step : ContractionInput)
    (hk : 2 ≤ Fintype.card V) (opt : Grid.Optimum edge price τ)
    (hp : ∀ u v, 0 ≤ price u v) (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (hy : Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 σ))
    (data : ∀ᶠ n : ℕ in atTop, 1 ≤ q n ∧
      (∃ H : Feasible edge price n (M n) (b n) (q n) (C n), Specialize H.Z) ∧
      CopyComparison n (Fintype.card V) (M n) (b n) (q n) (C n) τ D) :
    Tendsto (normalized C) atTop (𝓝 (τ * max (1 - ρ - σ) 0)) := by
  apply network_rate (D := loss (Fintype.card V) τ D) (Fintype.card V) hm hy
  · filter_upwards [data] with n hn
    obtain ⟨hq,⟨H,hs⟩,hc⟩ := hn
    rw [sub_add_eq_sub_sub]
    exact (bounds mat step hk opt hp hτ hD hq H hs hc).1
  · filter_upwards [data] with n hn
    obtain ⟨hq,⟨H,hs⟩,hc⟩ := hn
    exact (bounds mat step hk opt hp hτ hD hq H hs hc).2

end
end Discovery.Main
