import Discovery.Wires
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Local selection of a diagonal tensor

Each site compares its own incident wire indices with the local part of a
selected assignment. If all sites accept, a collection of local tests first
forces the assignment into a common fibre. Unique determination from a single
site then forces all labels to agree. The last theorem constructs the tests
and the injection by grouping assignments with equal local scores.
-/

namespace Discovery.Selection
open Discovery.Wires Finset
noncomputable section
open scoped Classical

variable {V E A K : Type} {src dst : E → V} {d : E → ℕ}

abbrev Assignment (d : E → ℕ) := (e : E) → Fin (d e)

/-- Agreement of wire indices visible at a particular site. -/
def Matches (src dst : E → V) (v : V) (i j : Assignment d) : Prop :=
  ∀ e, src e = v ∨ dst e = v → i e = j e

def diagonal (K : Type) [CommSemiring K] (x : V → A) : K :=
  if ∀ u v, x u = x v then 1 else 0

/-- A zero-one local table. It tests only the incident wires. -/
def selectNetwork (K : Type) [CommSemiring K] (src dst : E → V)
    (hd : ∀ e, 0 < d e) (pick : A ↪ Assignment d) : Network V E A K src dst where
  dim := d
  pos := hd
  table v i a := if Matches src dst v i (pick a) then 1 else 0
  locality := by
    intro v i j hij
    funext a
    have hiff : Matches src dst v i (pick a) ↔ Matches src dst v j (pick a) :=
      ⟨fun hi e he => (hij e he).symm.trans (hi e he),
       fun hj e he => (hij e he).trans (hj e he)⟩
    simp only [hiff]

/-- The tests recognise a fibre in which the incident variables at each
site determine every remaining wire variable. -/
structure Tests (src dst : E → V) (d : E → ℕ) where
  accept : V → Assignment d → Prop
  local_test : ∀ v i j, Matches src dst v i j → accept v i → accept v j
  recover : ∀ v i j, (∀ u, accept u i) → (∀ u, accept u j) →
    Matches src dst v i j → i = j

theorem unique_assignment (t : Tests src dst d) (pick : A ↪ Assignment d)
    (hok : ∀ a v, t.accept v (pick a)) (i : Assignment d) (x : V → A)
    (hm : ∀ v, Matches src dst v i (pick (x v))) :
    ∀ v, i = pick (x v) := by
  have hi (v : V) : t.accept v i :=
    t.local_test v _ i (fun e he => (hm v e he).symm) (hok (x v) v)
  exact fun v => t.recover v _ _ hi (hok (x v)) (hm v)

variable [Fintype V] [Nonempty V] [Fintype E] [DecidableEq E]

/-- Exact copying for any injection of labels into the locally distinguished
fibre. No field structure or positivity of scalars is needed. -/
theorem select_diagonal (K : Type) [CommSemiring K] (hd : ∀ e, 0 < d e)
    (t : Tests src dst d) (pick : A ↪ Assignment d)
    (hok : ∀ a v, t.accept v (pick a)) (x : V → A) :
    tensor (selectNetwork K src dst hd pick) x = diagonal K x := by
  let w := selectNetwork K src dst hd pick
  let term (i : Assignment d) := ∏ v, w.table v i (x v)
  have miss (i : Assignment d) (hmiss : ¬∀ v, Matches src dst v i (pick (x v))) :
      term i = 0 := by
    obtain ⟨v,hv⟩ := not_forall.mp hmiss
    exact prod_eq_zero (mem_univ v) (show w.table v i (x v) = 0 from if_neg hv)
  change (∑ i : Assignment d, term i) = diagonal K x
  by_cases hx : ∀ u v, x u = x v
  · obtain ⟨u⟩ := ‹Nonempty V›
    rw [sum_eq_single (pick (x u))]
    · rw [diagonal, if_pos hx]
      refine prod_eq_one fun v _ => ?_
      have hm : Matches src dst v (pick (x u)) (pick (x v)) := by
        rw [hx u v]
        exact fun _ _ => rfl
      exact if_pos hm
    · intro i _ hne
      exact miss i fun hm => hne (unique_assignment t pick hok i x hm u)
    · simp
  · rw [diagonal, if_neg hx]
    refine sum_eq_zero fun i _ => miss i fun hm => hx ?_
    have hu := unique_assignment t pick hok i x hm
    exact fun u v => pick.injective ((hu u).symm.trans (hu v))


section Scores
variable {T : Type} [Fintype T]

omit [Nonempty V] in
/-- Nonnegative defects vanish together precisely when the total local
score is zero. Individual local scores can have either sign. -/
theorem zero_scores_iff (z : V → ℤ) (D : T → ℤ) (hn : ∀ t, 0 ≤ D t)
    (hb : (∑ v, z v) = ∑ t, D t) :
    (∑ v, z v) = 0 ↔ ∀ t, D t = 0 := by
  rw [hb, sum_eq_zero_iff_of_nonneg (fun t _ => hn t)]
  simp

/-- Pigeonhole in the form needed for selecting r distinct assignments. -/
theorem large_pattern {I B : Type} [DecidableEq B] (s : Finset I) (pattern : I → B)
    (r : ℕ) (h : (r - 1) * (s.image pattern).card < s.card) :
    ∃ b ∈ s.image pattern, r ≤ (s.filter (fun i => pattern i = b)).card := by
  by_contra hn
  apply (not_le_of_gt h)
  refine card_le_mul_card_image s (r - 1) ?_
  intro b hb
  have hlt : ¬ r ≤ (s.filter (fun i => pattern i = b)).card := fun hr => hn ⟨b,hb,hr⟩
  omega

/-- Given a finite supply of valid assignments and a decomposition of a
nonnegative defect sum into locally observable integer scores, a large
enough supply yields an actual network for the r-label diagonal. The
network retains the original edge dimensions. -/
theorem select_by_scores (K : Type) [CommSemiring K] (hd : ∀ e, 0 < d e)
    (score : Assignment d → V → ℤ) (defect : Assignment d → T → ℤ)
    (local_score : ∀ v i j, Matches src dst v i j → score i v = score j v)
    (nonnegative : ∀ i t, 0 ≤ defect i t)
    (balance : ∀ i, (∑ v, score i v) = ∑ t, defect i t)
    (reconstruct : ∀ v i j, (∀ t, defect i t = 0) → (∀ t, defect j t = 0) →
      Matches src dst v i j → i = j)
    (s : Finset (Assignment d)) (valid : ∀ i ∈ s, ∀ t, defect i t = 0)
    (r : ℕ) (enough : (r - 1) * (s.image score).card < s.card) :
    ∃ w : Network V E (Fin r) K src dst, w.dim = d ∧
      ∀ x, tensor w x = diagonal K x := by
  obtain ⟨b,hb,hr⟩ := large_pattern s score r enough
  obtain ⟨i₀,hi₀,hb₀⟩ := mem_image.mp hb
  have hz (i : Assignment d) := zero_scores_iff (score i) (defect i) (nonnegative i) (balance i)
  have hbzero : (∑ v, b v) = 0 := by
    rw [← hb₀]
    exact (hz i₀).mpr (valid i₀ hi₀)
  have hgood (i : Assignment d) (hi : ∀ v, score i v = b v) : ∀ t, defect i t = 0 := by
    apply (hz i).mp
    rw [show score i = b from funext hi]
    exact hbzero
  let tests : Tests src dst d := {
    accept := fun v i => score i v = b v
    local_test := fun v i j hm hi => (local_score v i j hm).symm.trans hi
    recover := fun v i j hi hj hm => reconstruct v i j (hgood i hi) (hgood j hj) hm
  }
  have hr' : Fintype.card (Fin r) ≤ (s.filter (fun i => score i = b)).card := by
    simpa only [Fintype.card_fin] using hr
  obtain ⟨pick,hpick⟩ := Function.Embedding.exists_of_card_le_finset hr'
  have hok (a : Fin r) (v : V) : tests.accept v (pick a) := by
    have hm : pick a ∈ s.filter (fun i => score i = b) := hpick (Set.mem_range_self a)
    exact congrFun (mem_filter.mp hm).2 v
  exact ⟨selectNetwork K src dst hd pick, rfl, select_diagonal K hd tests pick hok⟩

end Scores

section Localize
variable {T U : Type} [Fintype T] [Fintype U]

/-- The columns may include a constant feature for the offset of the
affine fibre, in addition to the edge variables. -/
def gram (C : U → T → ℤ) (f g : U) : ℤ := ∑ t, C f t * C g t

omit [Fintype E] [DecidableEq E] in
/-- A sum of squared linear defects admits an integer local decomposition
when every nonorthogonal pair of columns is observable at some common site.
The individual local scores need not be nonnegative. -/
theorem localize_squares (C : U → T → ℤ) (X : Assignment d → U → ℤ)
    (visible : ∀ f g, gram C f g ≠ 0 → ∃ v, ∀ i j, Matches src dst v i j →
      X i f = X j f ∧ X i g = X j g) :
    ∃ score : Assignment d → V → ℤ,
      (∀ v i j, Matches src dst v i j → score i v = score j v) ∧
      ∀ i, (∑ v, score i v) = ∑ t, (∑ f, X i f * C f t)^2 := by
  have hex (f g : U) : ∃ v, ∀ i j, Matches src dst v i j →
      X i f * X i g * gram C f g = X j f * X j g * gram C f g := by
    by_cases hz : gram C f g = 0
    · exact ⟨Classical.choice ‹Nonempty V›, fun _ _ _ => by simp [hz]⟩
    · obtain ⟨v,hv⟩ := visible f g hz
      refine ⟨v, fun i j hm => ?_⟩
      rw [(hv i j hm).1, (hv i j hm).2]
  choose owner hown using hex
  let score (i : Assignment d) (v : V) : ℤ :=
    ∑ f, ∑ g, if owner f g = v then X i f * X i g * gram C f g else 0
  refine ⟨score, ?_, ?_⟩
  · intro v i j hm
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    by_cases h : owner f g = v
    · subst v
      simp only [if_true, hown f g i j hm]
    · simp [h]
  · intro i
    have hs (t : T) : (∑ f, X i f * C f t)^2 =
        ∑ f, ∑ g, (X i f * C f t) * (X i g * C g t) := by
      rw [pow_two, sum_mul]
      simp_rw [mul_sum]
    calc
      (∑ v, score i v) = ∑ f, ∑ g, X i f * X i g * gram C f g := by
        unfold score
        rw [sum_comm]
        refine sum_congr rfl fun f _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun g _ => ?_
        simp [Finset.sum_ite_eq]
      _ = ∑ f, ∑ g, ∑ t, (X i f * C f t) * (X i g * C g t) := by
        refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
        rw [gram, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        ring
      _ = _ := by
        simp_rw [hs]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun f _ => ?_
        rw [sum_comm]

end Localize


end
end Discovery.Selection
