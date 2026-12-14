import Capacity.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Taylor expansion for squarefree monomials

The coefficient indexed by a set of coordinates is the mixed partial in
those coordinates. The expansion groups subsets before evaluating a
polynomial, so all identities here hold in arbitrary commutative rings.
-/

namespace Capacity
open Finset
variable {m : ℕ} {R : Type*} [CommRing R]

private theorem reorder (c : Finset (Fin m) → R) (I : Finset (Fin m)) (x y : Fin m → R)
    (D : Finset (Finset (Fin m))) (hD : ∀ J ∈ D, I ⊆ J) :
    (∑ J ∈ D, jet c J x * ∏ i ∈ J \ I, y i) =
      ∑ A ∈ (univ : Finset (Finset (Fin m))).filter (fun A => I ⊆ A),
      ∑ J ∈ D.filter (fun J => J ⊆ A),
       c A * (∏ i ∈ A \ J, x i) * ∏ i ∈ J \ I, y i := by
  simp only [jet, sum_mul]
  apply Finset.sum_comm'
  intro J A
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h, Subset.trans (hD J h.1) h.2⟩, fun h => h.1⟩

private theorem union_sub {I A B : Finset (Fin m)} (h : B ⊆ A \ I) :
    (I ∪ B) \ I = B := by
  have hdis : Disjoint B I := by
    exact disjoint_left.mpr fun _ hi => (mem_sdiff.mp (h hi)).2
  simp [union_sdiff_distrib, sdiff_eq_self_of_disjoint hdis]

private theorem dif_sub (I A B : Finset (Fin m)) :
    A \ (I ∪ B) = (A \ I) \ B := by
  ext i
  simp only [mem_sdiff, mem_union, not_or, and_assoc]

/-- Translation by a sum can be done in two stages. -/
theorem jet_add (c : Finset (Fin m) → R) (I : Finset (Fin m)) (x y : Fin m → R) :
    jet c I (x+y) = jet (fun J => jet c J x) I y := by
  change jet c I (x+y) =
    ∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => I ⊆ J),
      jet c J x * ∏ i ∈ J \ I, y i
  rw [reorder c I x y _ (fun _ h => (mem_filter.mp h).2)]
  unfold jet
  refine sum_congr rfl ?_
  intro A hA
  have hIA := (mem_filter.mp hA).2
  rw [add_comm x y]
  simp only [Pi.add_apply, Finset.prod_add y x, mul_sum]
  refine sum_bij' (fun B _ => I ∪ B) (fun J _ => J \ I) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    have hBA := mem_powerset.mp hB
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, subset_union_left⟩,
      union_subset hIA (Subset.trans hBA sdiff_subset)⟩
  · intro J hJ
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hJ).2 (Subset.refl I))
  · intro B hB
    exact union_sub (mem_powerset.mp hB)
  · intro J hJ
    exact union_sdiff_of_subset (mem_filter.mp (mem_filter.mp hJ).1).2
  · intro B hB
    rw [union_sub (mem_powerset.mp hB), dif_sub, mul_assoc, mul_comm (∏ i ∈ B, y i)]

/-- Mixed partials at the origin recover the coefficients. -/
theorem jet_zero (c : Finset (Fin m) → R) (I : Finset (Fin m)) : jet c I 0 = c I := by
  unfold jet
  rw [sum_eq_single_of_mem I (mem_filter.mpr ⟨mem_univ _, Subset.refl _⟩)]
  · simp
  · intro A hA hne
    have h : ¬ A ⊆ I := fun ha => hne (Subset.antisymm ha (mem_filter.mp hA).2)
    obtain ⟨i, hi⟩ := sdiff_nonempty.mpr h
    rw [prod_eq_zero hi rfl, mul_zero]

/-- Translations commute. -/
theorem jet_comm (c : Finset (Fin m) → R) (I : Finset (Fin m)) (x y : Fin m → R) :
    jet (fun J => jet c J x) I y = jet (fun J => jet c J y) I x := by
  rw [← jet_add, ← jet_add, add_comm x y]

private theorem expand_slice (c : Finset (Fin m) → R) (I : Finset (Fin m))
    (x y : Fin m → R) {t : ℕ} (hi : I.card ≤ t) :
    (∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => I ⊆ J ∧ J.card = t),
      jet c J x * ∏ i ∈ J \ I, y i) =
    ∑ A ∈ (univ : Finset (Finset (Fin m))).filter (fun A => I ⊆ A), c A *
      ∑ B ∈ (A \ I).powersetCard (t - I.card),
        (∏ i ∈ (A \ I) \ B, x i) * ∏ i ∈ B, y i := by
  rw [reorder c I x y _ (fun _ h => (mem_filter.mp h).2.1)]
  refine sum_congr rfl ?_
  intro A hA
  have hIA := (mem_filter.mp hA).2
  rw [mul_sum]
  symm
  refine sum_bij' (fun B _ => I ∪ B) (fun J _ => J \ I) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBA, hcard⟩ := mem_powersetCard.mp hB
    have hdis : Disjoint I B :=
      (disjoint_left.mpr fun _ hb => (mem_sdiff.mp (hBA hb)).2).symm
    have hsize : (I ∪ B).card = t := by rw [card_union_of_disjoint hdis, hcard]; omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, subset_union_left, hsize⟩,
      union_subset hIA (Subset.trans hBA sdiff_subset)⟩
  · intro J hJ
    obtain ⟨hD,hJA⟩ := mem_filter.mp hJ
    obtain ⟨_,hIJ,ht⟩ := mem_filter.mp hD
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hJA (Subset.refl I),
      by rw [card_sdiff_of_subset hIJ, ht]⟩
  · intro B hB
    exact union_sub (mem_powersetCard.mp hB).1
  · intro J hJ
    exact union_sdiff_of_subset (mem_filter.mp (mem_filter.mp hJ).1).2.1
  · intro B hB
    rw [union_sub (mem_powersetCard.mp hB).1, dif_sub, mul_assoc]

/-- In a homogeneous polynomial, complementary layers in the expansion exchange
the two directions. A layer is indexed by the total size of the mixed partial. -/
theorem jet_add_degree (c : Finset (Fin m) → R) (I : Finset (Fin m)) (x y : Fin m → R)
    {d t : ℕ} (hc : ∀ A, A.card ≠ d → c A = 0) (hi : I.card ≤ t) (ht : t ≤ d) :
    (∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => I ⊆ J ∧ J.card = t),
      jet c J x * ∏ i ∈ J \ I, y i) =
    ∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => I ⊆ J ∧ J.card = d - t + I.card),
      jet c J y * ∏ i ∈ J \ I, x i := by
  rw [expand_slice c I x y hi,
    expand_slice c I y x (show I.card ≤ d - t + I.card by omega)]
  refine sum_congr rfl ?_
  intro A hA
  have hIA := (mem_filter.mp hA).2
  by_cases ha : A.card = d
  · have hcard : (A \ I).card = d - I.card := by rw [card_sdiff_of_subset hIA, ha]
    apply congrArg (c A * ·)
    refine sum_bij' (fun B _ => (A \ I) \ B) (fun B _ => (A \ I) \ B) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hB
      exact mem_powersetCard.mpr ⟨sdiff_subset, by
        rw [card_sdiff_of_subset hsub, hcard, hsize]; omega⟩
    · intro B hB
      obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hB
      exact mem_powersetCard.mpr ⟨sdiff_subset, by
        rw [card_sdiff_of_subset hsub, hcard, hsize]; omega⟩
    · intro B hB
      exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1
    · intro B hB
      exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1
    · intro B hB
      rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1, mul_comm]
  · rw [hc A ha, zero_mul, zero_mul]

/-- Taking both directions equal weights a mixed partial by the number of
intermediate subsets of the required size. -/
theorem jet_add_self (c : Finset (Fin m) → R) (I : Finset (Fin m)) (x : Fin m → R)
    {d t : ℕ} (hc : ∀ A, A.card ≠ d → c A = 0) (hi : I.card ≤ t) (ht : t ≤ d) :
    (∑ J ∈ (univ : Finset (Finset (Fin m))).filter (fun J => I ⊆ J ∧ J.card = t),
      jet c J x * ∏ i ∈ J \ I, x i) =
    ((d - I.card).choose (t - I.card) : R) * jet c I x := by
  have _ := ht
  rw [expand_slice c I x x hi]
  unfold jet
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro A hA
  have hIA := (mem_filter.mp hA).2
  by_cases ha : A.card = d
  · have hcard : (A \ I).card = d - I.card := by rw [card_sdiff_of_subset hIA, ha]
    have aux :
        (∑ B ∈ (A \ I).powersetCard (t - I.card),
        (∏ i ∈ (A \ I) \ B, x i) * ∏ i ∈ B, x i) =
        ∑ _B ∈ (A \ I).powersetCard (t - I.card), ∏ i ∈ A \ I, x i := by
      refine sum_congr rfl ?_
      intro B hB
      exact prod_sdiff (mem_powersetCard.mp hB).1
    rw [aux, sum_const, card_powersetCard, hcard, nsmul_eq_mul, mul_left_comm]
  · rw [hc A ha, zero_mul, zero_mul, mul_zero]
end Capacity
