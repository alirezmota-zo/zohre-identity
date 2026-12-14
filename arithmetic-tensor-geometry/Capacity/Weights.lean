import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Option

/-!
# Counting coefficient positions

An exponent vector of weight at most `n` is a multiset of variables.
Padding with one extra symbol gives an element of the symmetric power
of degree exactly `n` on `p+1` symbols.
-/

namespace Capacity

open Finset

/-- A common finite set of coefficient indices for degree at most `n` in `p` variables. -/
theorem card_degree {p n : ℕ} :
    ∃ s : Finset (Fin p →₀ ℕ), s.card ≤ (p+n).choose p ∧
      ∀ v : Fin p →₀ ℕ, v.sum (fun _ k => k) ≤ n → v ∈ s := by
  classical
  let decode (x : Sym (Option (Fin p)) n) := (x.1.filterMap id).toFinsupp
  refine ⟨univ.image decode, card_image_le.trans ?_, ?_⟩
  · rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
        show p+1+n-1 = p+n by omega, ← Nat.choose_symm (show p ≤ p+n by omega),
        Nat.add_sub_cancel_left]
  · intro v hv
    let t := v.toMultiset
    have ht : t.card ≤ n := by
      unfold t
      rw [Finsupp.card_toMultiset]
      exact hv
    let u : Multiset (Option (Fin p)) := t.map some + Multiset.replicate (n-t.card) none
    have hu : u.card = n := by
      simp only [u, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
      omega
    have hnone (j : ℕ) :
        (Multiset.replicate j (none : Option (Fin p))).filterMap id = 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Multiset.replicate_succ, Multiset.filterMap_cons_none _ _ rfl, ih]
    refine mem_image.mpr ⟨⟨u, hu⟩, mem_univ _, ?_⟩
    change (u.filterMap id).toFinsupp = v
    dsimp only [u]
    rw [Multiset.filterMap_add, Multiset.filterMap_map, hnone, add_zero]
    change (t.filterMap some).toFinsupp = v
    rw [Multiset.filterMap_some]
    exact Finsupp.toMultiset_toFinsupp v

end Capacity
