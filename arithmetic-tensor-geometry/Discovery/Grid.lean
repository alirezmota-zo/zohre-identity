import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fractional cut problem on an even square grid

Use two oriented slots for each undirected edge. Their capacities add, with
each slot counted exactly once in costs and in every cut it crosses. Thus
the allocation can be split arbitrarily between the two orientations.
-/

namespace Discovery.Grid
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Use a symmetric relation and symmetric prices for an undirected network. -/
def cost (price x : V → V → ℝ) : ℝ := ∑ u, ∑ v, price u v * x u v

def crossing (S : Finset V) (u v : V) (a : ℝ) : ℝ :=
  if (u ∈ S ↔ v ∈ S) then 0 else a

def cut (x : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ u, ∑ v, crossing S u v (x u v)

structure Feasible (edge : V → V → Prop) (x : V → V → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ x u v
  support : ∀ u v, ¬edge u v → x u v = 0
  demand : ∀ S : Finset V, (∃ u, u ∈ S) → (∃ v, v ∉ S) → 1 ≤ cut x S

def Optimum (edge : V → V → Prop) (price : V → V → ℝ) (a : ℝ) : Prop :=
  (∃ x, Feasible edge x ∧ cost price x = a) ∧
  ∀ x, Feasible edge x → a ≤ cost price x


/-- A common positive threshold across all nontrivial cuts gives a
lower bound on total cost, by scaling to the unit cut problem. -/
theorem scale_lower {edge : V → V → Prop} {price x : V → V → ℝ} {a t : ℝ}
    (ho : Optimum edge price a) (ht : 0 < t)
    (hn : ∀ u v, 0 ≤ x u v)
    (hs : ∀ u v, ¬edge u v → x u v = 0)
    (hd : ∀ S : Finset V, (∃ u, u ∈ S) → (∃ v, v ∉ S) → t ≤ cut x S) :
    a * t ≤ cost price x := by
  let y (u v : V) := x u v / t
  have hy : Feasible edge y := by
    refine ⟨fun u v => div_nonneg (hn u v) ht.le, ?_, ?_⟩
    · intro u v huv
      simp [y, hs u v huv]
    · intro S h₁ h₂
      have hc : cut y S = cut x S / t := by
        unfold cut
        rw [Finset.sum_div]
        refine sum_congr rfl fun u _ => ?_
        rw [Finset.sum_div]
        refine sum_congr rfl fun v _ => ?_
        unfold crossing
        split <;> simp [y]
      rw [hc]
      exact (one_le_div ht).mpr (hd S h₁ h₂)
  have he : cost price y = cost price x / t := by
    unfold cost
    simp only [y, Finset.sum_div, mul_div_assoc]
  exact (le_div_iff₀ ht).mp ((ho.2 y hy).trans_eq he)

omit [Fintype V] in
private theorem cross_bound (u v i : V) (a : ℝ) (ha : 0 ≤ a) :
    crossing {i} u v a ≤ (if i = u then a else 0) + (if i = v then a else 0) := by
  by_cases hu : i = u <;> by_cases hv : i = v <;>
    simp [crossing, eq_comm, hu, hv] <;> grind

theorem singleton_lower [Nontrivial V] {edge : V → V → Prop} {price x : V → V → ℝ}
    (hp : ∀ u v, edge u v → 1 ≤ price u v) (hx : Feasible edge x) :
    (Fintype.card V : ℝ) / 2 ≤ cost price x := by
  have hsum : (Fintype.card V : ℝ) ≤ ∑ i : V, cut x {i} := by
    calc
      _ = ∑ _i : V, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i _ => hx.demand {i} ⟨i, by simp⟩ ?_
        obtain ⟨v,hv⟩ := exists_ne i
        exact ⟨v, by simpa using hv⟩
  have htwo : (∑ i : V, cut x {i}) ≤ cost price x + cost price x := by
    unfold cut cost
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have hle : x u v ≤ price u v * x u v := by
      by_cases he : edge u v
      · exact le_mul_of_one_le_left (hx.nonneg u v) (hp u v he)
      · simp [hx.support u v he]
    calc
      _ ≤ ∑ i : V, ((if i = u then x u v else 0) + (if i = v then x u v else 0)) :=
        sum_le_sum fun i _ => cross_bound u v i _ (hx.nonneg u v)
      _ = x u v + x u v := by simp [sum_add_distrib, Finset.sum_ite_eq']
      _ ≤ _ := add_le_add hle hle
  linarith

/-- A finite injective successor with just one orbit. The connectedness
condition says every predicate invariant along the successor is constant. -/
structure SingleCycle (f : V → V) : Prop where
  inj : Function.Injective f
  connected : ∀ P : V → Prop, (∀ u, P u ↔ P (f u)) → ∀ u v, P u ↔ P v

omit [Fintype V] in
private theorem exit_exists {f : V → V} (hf : SingleCycle f) (S : Finset V)
    (h₁ : ∃ u, u ∈ S) (h₂ : ∃ v, v ∉ S) :
    ∃ u, u ∈ S ∧ f u ∉ S := by
  by_contra hn
  have hclosed : ∀ u, u ∈ S → f u ∈ S :=
    fun u hu => Classical.byContradiction fun h => hn ⟨u, hu, h⟩
  have hsub : S.image f ⊆ S := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact hclosed u hu
  have him : S.image f = S :=
    eq_of_subset_of_card_le hsub (card_image_of_injective S hf.inj).ge
  have hinv : ∀ u, u ∈ S ↔ f u ∈ S := by
    intro u
    refine ⟨hclosed u, fun hu => ?_⟩
    obtain ⟨v,hv,hvu⟩ := mem_image.mp (show f u ∈ S.image f by rwa [him])
    exact hf.inj hvu ▸ hv
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  exact hv ((hf.connected (fun w => w ∈ S) hinv u v).mp hu)

/-- Place half a unit on each step of a Hamiltonian cycle. -/
noncomputable def onCycle (f : V → V) (u v : V) : ℝ := if v = f u then 1/2 else 0

theorem cycle_feasible {edge : V → V → Prop} {f : V → V}
    (hf : SingleCycle f) (he : ∀ u, edge u (f u)) : Feasible edge (onCycle f) := by
  constructor
  · intro u v
    unfold onCycle
    split <;> norm_num
  · intro u v h
    have hn : v ≠ f u := by
      intro hv
      subst v
      exact h (he u)
    simp [onCycle, hn]
  · intro S h₁ h₂
    obtain ⟨u,hu,hu'⟩ := exit_exists hf S h₁ h₂
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    obtain ⟨v,hv,hv'⟩ := exit_exists hf Sᶜ ⟨b, by simpa using hb⟩ ⟨a, by simpa using ha⟩
    have hv₀ : v ∉ S := by simpa using hv
    have hv₁ : f v ∈ S := by simpa using hv'
    have huv : u ≠ v := fun h => hv₀ (h ▸ hu)
    let g : V → ℝ := fun z => ∑ w : V, crossing S z w (onCycle f z w)
    have hg : ∀ z, g z = crossing S z (f z) (1/2) := by
      intro z
      dsimp [g]
      rw [sum_eq_single (f z)]
      · simp [onCycle]
      · intro w _ hw
        simp [crossing, onCycle, hw]
      · simp
    have hpos : ∀ z, 0 ≤ g z := by
      intro z
      rw [hg]
      unfold crossing
      split <;> norm_num
    change (1 : ℝ) ≤ ∑ z : V, g z
    calc
      (1 : ℝ) = ∑ z ∈ ({u,v} : Finset V), g z := by
        rw [sum_pair huv, hg, hg]
        norm_num [crossing, hu, hu', hv₀, hv₁]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hpos z)

theorem cycle_optimum [Nontrivial V] {edge : V → V → Prop} (price : V → V → ℝ)
    (hp : ∀ u v, edge u v → 1 ≤ price u v) {f : V → V} (hf : SingleCycle f)
    (he : ∀ u, edge u (f u)) (hw : ∀ u, price u (f u) = 1) :
    Optimum edge price ((Fintype.card V : ℝ) / 2) := by
  refine ⟨⟨onCycle f, cycle_feasible hf he, ?_⟩, fun _ hx => singleton_lower hp hx⟩
  unfold cost
  have hrow (u : V) : (∑ v : V, price u v * onCycle f u v) = 1/2 := by
    rw [sum_eq_single (f u)]
    · simp [onCycle, hw]
    · intro v _ h
      simp [onCycle, h]
    · simp
  simp_rw [hrow]
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ## A Hamiltonian cycle on the even square grid -/

abbrev Point (h : ℕ) := Fin h × Fin h

/-- Integer coordinates of the successor. The first column is reserved
for returning to the starting corner after the serpentine traversal. -/
def step (h i j : ℕ) : ℕ × ℕ :=
  if j = 0 then
    if i = 0 then (0,1) else (i-1,0)
  else if i % 2 = 0 then
    if j+1 < h then (i,j+1) else (i+1,j)
  else if 1 < j ∨ i+1 = h then (i,j-1) else (i+1,1)

variable {h : ℕ}

private theorem step_lt (hh : 2 ≤ h) (ev : h % 2 = 0)
    (i j : ℕ) (hi : i < h) (hj : j < h) :
    (step h i j).1 < h ∧ (step h i j).2 < h := by
  unfold step
  split_ifs <;> simp only <;> omega

def snake (hh : 2 ≤ h) (ev : h % 2 = 0) (p : Point h) : Point h :=
  let b := step_lt hh ev p.1.val p.2.val p.1.isLt p.2.isLt
  (⟨_,b.1⟩, ⟨_,b.2⟩)

def Neighbour (u v : Point h) : Prop :=
  (u.1 = v.1 ∧ (u.2.val+1 = v.2.val ∨ v.2.val+1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val+1 = v.1.val ∨ v.1.val+1 = u.1.val))

theorem snake_neighbour (hh : 2 ≤ h) (ev : h % 2 = 0) (u : Point h) :
    Neighbour u (snake hh ev u) := by
  have hn (i j : ℕ) : (i = (step h i j).1 ∧
      (j+1 = (step h i j).2 ∨ (step h i j).2+1 = j)) ∨
      (j = (step h i j).2 ∧ (i+1 = (step h i j).1 ∨ (step h i j).1+1 = i)) := by
    unfold step
    split_ifs <;> simp <;> omega
  simp only [Neighbour, Fin.ext_iff]
  exact hn u.1.val u.2.val

set_option maxHeartbeats 1000000 in
private theorem step_inj (_hh : 2 ≤ h) (ev : h % 2 = 0)
    (a b c d : ℕ) (ha : a < h) (hb : b < h) (hc : c < h) (hd : d < h)
    (he : step h a b = step h c d) : a = c ∧ b = d := by
  unfold step at he
  repeat' first | split at he
  all_goals simp only [Prod.mk.injEq] at he
  all_goals omega

theorem snake_injective (hh : 2 ≤ h) (ev : h % 2 = 0) :
    Function.Injective (snake hh ev) := by
  intro u v huv
  have he : step h u.1.val u.2.val = step h v.1.val v.2.val :=
    congrArg (fun p : Point h => (p.1.val, p.2.val)) huv
  have hr := step_inj hh ev _ _ _ _ u.1.isLt u.2.isLt v.1.isLt v.2.isLt he
  exact Prod.ext (Fin.ext hr.1) (Fin.ext hr.2)

/-- Connectivity proved directly from the local successor rules. -/
private theorem step_connected (hh : 2 ≤ h) (Q : ℕ → ℕ → Prop)
    (hs : ∀ i j, i < h → j < h → (Q i j ↔ Q (step h i j).1 (step h i j).2))
    (i j : ℕ) (hi : i < h) (hj : j < h) : Q i j ↔ Q 0 1 := by
  have row_step (r c : ℕ) (hr : r < h) (hc : 0 < c) (hsucc : c+1 < h) :
      Q r c ↔ Q r (c+1) := by
    by_cases hr0 : r % 2 = 0
    · simpa [step, Nat.ne_of_gt hc, hr0, hsucc] using hs r c hr (by omega)
    · have hc2 : 1 < c+1 := by omega
      simpa [step, hr0, hc2] using (hs r (c+1) hr hsucc).symm
  have row (r c : ℕ) (hr : r < h) (hc : 0 < c) (hc' : c < h) :
      Q r c ↔ Q r 1 := by
    induction c with
    | zero => omega
    | succ c ih =>
      by_cases h0 : c = 0
      · subst c
        rfl
      · exact (row_step r c hr (by omega) hc').symm.trans (ih (by omega) (by omega))
  have vertical (r : ℕ) (hr : r+1 < h) : Q r 1 ↔ Q (r+1) 1 := by
    by_cases hr0 : r % 2 = 0
    · have h1 : h-1 ≠ 0 := by omega
      have h2 : ¬h-1+1 < h := by omega
      have hl : Q r (h-1) ↔ Q (r+1) (h-1) := by
        simpa [step,h1,h2,hr0] using hs r (h-1) (by omega) (by omega)
      exact (row r (h-1) (by omega) (by omega) (by omega)).symm.trans
        (hl.trans (row (r+1) (h-1) hr (by omega) (by omega)))
    · simpa [step,hr0,Nat.ne_of_lt hr] using hs r 1 (by omega) (by omega)
  have rows (r : ℕ) (hr : r < h) : Q r 1 ↔ Q 0 1 := by
    induction r with
    | zero => rfl
    | succ r ih => exact (vertical r hr).symm.trans (ih (by omega))
  have first (r : ℕ) (hr : r < h) : Q r 0 ↔ Q 0 1 := by
    induction r with
    | zero => simpa [step] using hs 0 0 hr hr
    | succ r ih =>
      have hl : Q (r+1) 0 ↔ Q r 0 := by simpa [step] using hs (r+1) 0 hr (by omega)
      exact hl.trans (ih (by omega))
  by_cases hj0 : j = 0
  · subst j
    exact first i hi
  · exact (row i j hi (by omega) hj).trans (rows i hi)

theorem snake_singleCycle (hh : 2 ≤ h) (ev : h % 2 = 0) : SingleCycle (snake hh ev) := by
  refine ⟨snake_injective hh ev, ?_⟩
  intro P hp u v
  let Q (i j : ℕ) := ∃ hi : i < h, ∃ hj : j < h, P (⟨i,hi⟩, ⟨j,hj⟩)
  have hq (i j : ℕ) (hi : i < h) (hj : j < h) : Q i j ↔ P (⟨i,hi⟩, ⟨j,hj⟩) := by
    exact ⟨fun ⟨_,_,he⟩ => he, fun he => ⟨hi,hj,he⟩⟩
  have hs (i j : ℕ) (hi : i < h) (hj : j < h) :
      Q i j ↔ Q (step h i j).1 (step h i j).2 := by
    have ht := step_lt hh ev i j hi hj
    rw [hq i j hi hj, hq _ _ ht.1 ht.2]
    exact hp (⟨i,hi⟩, ⟨j,hj⟩)
  have hc (a : Point h) : P a ↔ Q 0 1 :=
    (hq _ _ a.1.isLt a.2.isLt).symm.trans (step_connected hh Q hs _ _ a.1.isLt a.2.isLt)
  exact (hc u).trans (hc v).symm

/-- The square grid may have extra wires of arbitrary prices at least one.
Every such network has an exact optimum of h²/2 on an even side length. -/
theorem even_grid_optimum (hh : 2 ≤ h) (ev : h % 2 = 0)
    {edge : Point h → Point h → Prop} (price : Point h → Point h → ℝ)
    (hp : ∀ u v, edge u v → 1 ≤ price u v)
    (he : ∀ u v, Neighbour u v → edge u v)
    (hw : ∀ u v, Neighbour u v → price u v = 1) :
    Optimum edge price ((h : ℝ)^2 / 2) := by
  letI : Nontrivial (Point h) := by
    refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    intro heq
    have hh' := congrArg (fun p : Point h => p.2.val) heq
    exact Nat.zero_ne_one hh'
  have hx := cycle_optimum price hp (snake_singleCycle hh ev)
    (fun u => he _ _ (snake_neighbour hh ev u))
    (fun u => hw _ _ (snake_neighbour hh ev u))
  simpa [Point, Fintype.card_prod, Fintype.card_fin, pow_two] using hx

theorem nearest_grid (hh : 2 ≤ h) (ev : h % 2 = 0) :
    Optimum (Neighbour (h := h)) (fun _ _ => 1) ((h : ℝ)^2 / 2) :=
  even_grid_optimum hh ev _ (fun _ _ _ => le_rfl) (fun _ _ he => he) (fun _ _ _ => rfl)

theorem six_by_six : Optimum (Neighbour (h := 6)) (fun _ _ => 1) 18 := by
  convert nearest_grid (h := 6) (by decide) (by decide) using 1
  norm_num


/-! ## Euclidean prices, allowing every pair -/

def gap (a b : ℕ) : ℕ := (a - b) + (b - a)

noncomputable def euclidean (u v : Point h) : ℝ :=
  Real.sqrt ((gap u.1.val v.1.val : ℝ)^2 + (gap u.2.val v.2.val : ℝ)^2)

private theorem one_le_gap_sq (a b : ℕ) (hne : a ≠ b) :
    1 ≤ (gap a b : ℝ)^2 := by
  have h1 : 1 ≤ gap a b := by unfold gap; omega
  have h2 : (1 : ℝ) ≤ (gap a b : ℝ) := by exact_mod_cast h1
  nlinarith

theorem euclidean_lower (u v : Point h) (hne : u ≠ v) : 1 ≤ euclidean u v := by
  unfold euclidean
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  by_cases hi : u.1.val = v.1.val
  · have hj : u.2.val ≠ v.2.val := fun e => hne (Prod.ext (Fin.ext hi) (Fin.ext e))
    exact le_add_of_nonneg_of_le (sq_nonneg _) (one_le_gap_sq _ _ hj)
  · exact le_add_of_le_of_nonneg (one_le_gap_sq _ _ hi) (sq_nonneg _)

theorem neighbour_price (u v : Point h) (he : Neighbour u v) : euclidean u v = 1 := by
  simp only [Neighbour, Fin.ext_iff] at he
  rcases he with ⟨hr,hc⟩ | ⟨hc,hr⟩
  · have h₁ : gap u.1.val v.1.val = 0 := by unfold gap; omega
    have h₂ : gap u.2.val v.2.val = 1 := by unfold gap; omega
    simp [euclidean, h₁, h₂]
  · have h₁ : gap u.1.val v.1.val = 1 := by unfold gap; omega
    have h₂ : gap u.2.val v.2.val = 0 := by unfold gap; omega
    simp [euclidean, h₁, h₂]

/-- On the complete Euclidean graph of an even square grid the attained
minimum cut-covering cost also equals half the number of vertices. -/
theorem euclidean_grid (hh : 2 ≤ h) (ev : h % 2 = 0) :
    Optimum (fun u v : Point h => u ≠ v) euclidean ((h : ℝ)^2 / 2) := by
  apply even_grid_optimum hh ev euclidean euclidean_lower _ neighbour_price
  intro u v huv heq
  subst v
  simp [Neighbour] at huv


end Discovery.Grid
