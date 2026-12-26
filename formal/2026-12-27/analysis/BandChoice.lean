import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selection of one assignment of signs for all active bands.
The separation and uniform future-displacement estimates are inputs. -/
namespace BandChoice
open Filter Function
open scoped Topology
abbrev Signs := ℕ → Bool

noncomputable def choose (R : ℕ → Signs → ℝ) (j : ℕ) (x : Signs) : Bool :=
  decide (|R j (update x j false)| ≤ |R j (update x j true)|)

noncomputable def stages (R : ℕ → Signs → ℝ) : ℕ → Signs
  | 0 => fun _ => false
  | (j+1) => update (stages R j) j (choose R j (stages R j))

noncomputable def assignment (R : ℕ → Signs → ℝ) : Signs := fun i => stages R (i+1) i

theorem fixed (R : ℕ → Signs → ℝ) (i j : ℕ) (h : i ≤ j) :
    assignment R i = stages R (j+1) i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [ih]
    change stages R (j+1) i = (update (stages R (j+1)) (j+1) (choose R (j+1) (stages R (j+1)))) i
    rw [update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hj))]

theorem large_stage (R : ℕ → Signs → ℝ) {c : ℝ} {j : ℕ}
    (h : ∀ x, 2*c ≤ |R j (update x j true) - R j (update x j false)|) :
    c ≤ |R j (stages R (j+1))| := by
  have hsum := (h (stages R j)).trans (abs_sub _ _)
  rw [stages]
  unfold choose
  by_cases ha : |R j (update (stages R j) j false)| ≤ |R j (update (stages R j) j true)|
  · rw [decide_eq_true ha]
    linarith
  · rw [decide_eq_false ha]
    linarith

/-- The same sign sequence produces a coefficient bounded away from zero
at every sufficiently late selected index. Any simultaneous list property
proved for every assignment is retained. -/
theorem coefficient_obstruction (r : ℕ → Signs → ℝ) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) {c : ℝ} (hc : 0 < c)
    (sep : ∀ᶠ j in atTop, ∀ x, 2*c ≤
      |r (n j) (update x j true) - r (n j) (update x j false)|)
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (future : ∀ᶠ j in atTop, ∀ x y : Signs, (∀ i ≤ j, x i = y i) →
      |r (n j) x - r (n j) y| ≤ err j)
    (P : Signs → Prop) (hp : ∀ x, P x) :
    ∃ x, P x ∧ (∀ᶠ j in atTop, c/2 ≤ |r (n j) x|) ∧
      ¬ Tendsto (fun k => r k x) atTop (𝓝 0) := by
  let R := fun j => r (n j)
  let x := assignment R
  have hh : ∀ᶠ j in atTop, c/2 ≤ |r (n j) x| := by
    filter_upwards [sep, future, he.eventually (gt_mem_nhds (show 0 < c/2 by positivity))]
      with j hs hf he'
    have hb : c ≤ |r (n j) (stages R (j+1))| := large_stage R hs
    have hu := (abs_abs_sub_abs_le_abs_sub _ _).trans (hf x (stages R (j+1))
      (fun i h => fixed R i j h))
    linarith [(abs_le.mp hu).1]
  refine ⟨x, hp x, hh, ?_⟩
  intro ht
  have h0 : Tendsto (fun j => |r (n j) x|) atTop (𝓝 0) := by
    simpa using (ht.comp hn).abs
  have := le_of_tendsto_of_tendsto tendsto_const_nhds h0 hh
  linarith

end BandChoice
#print axioms BandChoice.fixed
#print axioms BandChoice.large_stage
#print axioms BandChoice.coefficient_obstruction
