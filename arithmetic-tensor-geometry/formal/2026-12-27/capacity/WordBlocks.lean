import WordSymmetry
import TwelveProduct

/-! Passing independence to a subset of one residue and to mutually
separated blocks in an incidence matrix. -/
noncomputable section
namespace Twelve
open Finset Descending

variable {v : ℕ} {G : Type} [AddCommGroup G]
variable {J S Z : Type} [Fintype J] [Fintype Z]

/-- Turn a kernel vector on a subset of the words in a good residue into a
kernel vector on the whole residue, with zero entries outside the subset. -/
theorem good_subset (h : Coeff v G) (g : G) (good : bad h g = false)
    (word : J → Word v) (hg : ∀ j, hashWord h (word j) = g)
    (c : J → ZMod 2) (hc : ∑ j, c j = 0)
    (hbit : ∀ t, ∑ j, c j * bit (word j t) = 0) (i : J)
    (unique : ∀ j, c j ≠ 0 → word j = word i → j = i) :
    c i = 0 := by
  classical
  let d := fun z => ∑ j, if word j = z then c j else 0
  have no : ¬ Dependent h g := by simpa [bad] using good
  by_contra hi
  apply no
  refine ⟨d,?_,?_,?_,?_⟩
  · intro hd
    have he : d (word i) = c i := by
      unfold d
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        split
        · exact by_contra fun hne => hj (unique j hne (by assumption))
        · rfl
      · simp
    exact hi (he.symm.trans (congrFun hd _))
  · intro z hz
    by_contra hn
    apply hz
    apply sum_eq_zero
    intro j _
    exact if_neg (fun he : word j = z => hn (he ▸ hg j))
  · unfold d
    rw [sum_comm]
    simpa using hc
  · intro t
    simp only [d, sum_mul]
    rw [sum_comm]
    simpa [ite_mul] using hbit t

/-- Restricting a row relation to a block preserves any linear combination
of the indicator columns of a site whenever the site label determines
membership of the block within this fibre. -/
theorem restrict_site [DecidableEq Z] (label : J → Z)
    (c : J → ZMod 2) (hc : ∀ z, ∑ j, c j * (if z = label j then 1 else 0) = 0)
    (m : J → Prop) [DecidablePred m]
    (hm : ∀ i j, label i = label j → m i → m j) (f : Z → ZMod 2) :
    ∑ j, (if m j then c j else 0) * f (label j) = 0 := by
  classical
  let w (z : Z) := if ∃ i, label i = z ∧ m i then f z else 0
  have he (j : J) : (if m j then c j else 0) * f (label j) = c j * w (label j) := by
    have hi : (∃ i, label i = label j ∧ m i) ↔ m j :=
      ⟨fun ⟨i, e, h⟩ => hm i j e h, fun h => ⟨j,rfl,h⟩⟩
    by_cases h : m j <;> simp [w,hi,h]
  calc
    _ = ∑ j, c j * w (label j) := sum_congr rfl fun j _ => he j
    _ = ∑ z, (∑ j, c j * (if z = label j then 1 else 0)) * w z := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp
    _ = _ := by simp only [hc, zero_mul, sum_const_zero]

/-- Good binary residues give full row rank even for boundary fibres and
for a disjoint union of blocks indexed by an auxiliary digit vector. -/
theorem block_rank {I Y : Type} [Fintype I] [Fintype S] [Nonempty S] [DecidableEq Z]
    (x : I → S → Z) (a : I → ℕ) (n : ℕ) (h : Coeff v G) (g : G)
    (good : bad h g = false) (word : I → Word v) (group : I → Y)
    (hg : ∀ i, a i = n → hashWord h (word i) = g)
    (decode : ∀ t, ∃ (s : S) (f : Z → ZMod 2), ∀ i, bit (word i t) = f (x i s))
    (separate : ∀ i j, a i = n → a j = n → ∀ s, x i s = x j s → group i = group j)
    (inject : ∀ i j, a i = n → a j = n → group i = group j → word i = word j → i = j) :
    (incidence x a n).rank = Fintype.card {i // a i = n} := by
  classical
  apply LinearIndependent.rank_matrix
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let m (j : {j // a j = n}) := group j.val = group i.val
  let d := fun j => if m j then c j else 0
  have hs (s : S) (f : Z → ZMod 2) : ∑ j, d j * f (x j.val s) = 0 := by
    apply restrict_site (fun j => x j.val s) c _ m _ f
    · intro z
      simpa only [sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.row,
        incidence,Matrix.of_apply] using congrFun hc (s,z)
    · intro j k he hj
      exact (separate _ _ j.property k.property s he).symm.trans hj
  have hd : d i = 0 := by
    apply good_subset h g good (fun j => word j.val) (fun j => hg _ j.property) d _ _ i
    · intro j hj hw
      have eq : m j := by
        by_contra hn
        exact hj (if_neg hn)
      exact Subtype.ext (inject _ _ j.property i.property eq hw)
    · obtain ⟨s⟩ := (inferInstance : Nonempty S)
      simpa using hs s (fun _ => 1)
    · intro t
      obtain ⟨s,f,hf⟩ := decode t
      simp_rw [hf]
      exact hs s f
  simpa [d,m] using hd

#print axioms good_subset
#print axioms restrict_site
#print axioms block_rank
end Twelve
end
