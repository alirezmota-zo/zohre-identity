import Capacity.Expand
import Mathlib.Data.Nat.Choose.Basic

/-!
# Propagation of mixed partial identities

We group the Taylor expansion by the number of coordinates in the mixed
partial. Each such group can be read in either order. This gives a direct
algebraic proof of the degree bound along sums of allowed directions.
-/

namespace Capacity
open Finset
variable {m : ℕ} {R : Type*} [CommRing R]

/-- It suffices to annihilate one of the complementary layers in each pair. -/
private theorem jet_vanish (c : Finset (Fin m) → R) (I : Finset (Fin m))
    (x y : Fin m → R) {d : ℕ} (hc : ∀ A, A.card ≠ d → c A = 0)
    (hxy : ∀ t : ℕ, I.card ≤ t → t ≤ d →
      (∀ J : Finset (Fin m), J.card = t → jet c J x = 0) ∨
      (∀ J : Finset (Fin m), J.card = d - t + I.card → jet c J y = 0)) :
    jet c I (x+y) = 0 := by
  let D := (univ : Finset (Finset (Fin m))).filter (fun J => I ⊆ J)
  rw [jet_add]
  change (∑ J ∈ D, jet c J x * ∏ i ∈ J \ I, y i) = 0
  have hmap : ∀ J ∈ D, J.card ∈ D.image Finset.card :=
    fun J hJ => mem_image_of_mem _ hJ
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hmap]
  refine sum_eq_zero ?_
  intro t ht
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp ht
  have hi : I.card ≤ J.card := card_le_card (mem_filter.mp hJ).2
  dsimp only [D]
  rw [filter_filter]
  by_cases h : J.card ≤ d
  · rcases hxy J.card hi h with hx | hy
    · refine sum_eq_zero ?_
      intro K hK
      rw [hx K (mem_filter.mp hK).2.2, zero_mul]
    · rw [jet_add_degree c I x y hc hi h]
      refine sum_eq_zero ?_
      intro K hK
      rw [hy K (mem_filter.mp hK).2.2, zero_mul]
  · refine sum_eq_zero ?_
    intro K hK
    have he := (mem_filter.mp hK).2.2
    have hbig : jet c K x = 0 := by
      unfold jet
      refine sum_eq_zero ?_
      intro A hA
      have hk : K.card ≤ A.card := card_le_card (mem_filter.mp hA).2
      rw [hc A (by omega), zero_mul]
    rw [hbig, zero_mul]

/-- Low mixed partials vanishing in one direction and the remaining
complementary partials vanishing in the other force the value to vanish. -/
theorem jet_kill (c : Finset (Fin m) → R) {d s : ℕ} (x y : Fin m → R)
    (hc : ∀ A, A.card ≠ d → c A = 0)
    (hx : ∀ I : Finset (Fin m), I.card + s < d → jet c I x = 0)
    (hy : ∀ I : Finset (Fin m), I.card ≤ s → jet c I y = 0) :
    jet c ∅ (x+y) = 0 := by
  refine jet_vanish c ∅ x y hc ?_
  intro t _ ht
  by_cases h : t+s < d
  · exact .inl fun J hJ => hx J (by omega)
  · refine .inr fun J hJ => hy J ?_
    rw [card_empty] at hJ
    omega

/-- Degree bounds in two directions add upon translation by their sum. -/
theorem jet_drop_add (c : Finset (Fin m) → R) {d s t : ℕ} (x y : Fin m → R)
    (hc : ∀ A, A.card ≠ d → c A = 0)
    (hx : ∀ I : Finset (Fin m), I.card + s < d → jet c I x = 0)
    (hy : ∀ I : Finset (Fin m), I.card + t < d → jet c I y = 0)
    (I : Finset (Fin m)) (hi : I.card + (s+t) < d) :
    jet c I (x+y) = 0 := by
  refine jet_vanish c I x y hc ?_
  intro j _ hj
  by_cases h : j+s < d
  · exact .inl fun J hJ => hx J (by omega)
  · exact .inr fun J hJ => hy J (by omega)

/-- In characteristic zero, a vanishing homogeneous layer forces all lower
orders of mixed partials to vanish in that direction. -/
theorem jet_drop [NoZeroDivisors R] [CharZero R]
    (c : Finset (Fin m) → R) {d r : ℕ} (x : Fin m → R)
    (hc : ∀ A, A.card ≠ d → c A = 0) (hr : 1 ≤ r) (hd : r ≤ d)
    (hx : ∀ I : Finset (Fin m), I.card = d-r → jet c I x = 0)
    (I : Finset (Fin m)) (hi : I.card + (r-1) < d) : jet c I x = 0 := by
  have hit : I.card ≤ d-r := by omega
  have htd : d-r ≤ d := by omega
  have hp : ((d-I.card).choose (d-r-I.card) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  refine (mul_eq_zero.mp (?_ : ((d-I.card).choose (d-r-I.card) : R) * jet c I x = 0)).resolve_left hp
  rw [← jet_add_self c I x hc hit htd]
  refine sum_eq_zero ?_
  intro J hJ
  rw [hx J (mem_filter.mp hJ).2.2, zero_mul]

/-- On a sum of M allowed directions the maximum directional degree is at
most M times the single-direction bound. -/
theorem jet_drop_sum [NoZeroDivisors R] [CharZero R]
    (c : Finset (Fin m) → R) {d r M : ℕ} (x : Fin M → Fin m → R)
    (hc : ∀ A, A.card ≠ d → c A = 0) (hr : 1 ≤ r) (hd : r ≤ d)
    (hx : ∀ j (I : Finset (Fin m)), I.card = d-r → jet c I (x j) = 0) :
    ∀ I : Finset (Fin m), I.card + M*(r-1) < d → jet c I (∑ j, x j) = 0 := by
  have aux (S : Finset (Fin M)) :
      ∀ I : Finset (Fin m), I.card + S.card*(r-1) < d → jet c I (∑ j ∈ S, x j) = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro I hI
      rw [sum_empty, jet_zero, hc I (by omega)]
    | @insert j S hj ih =>
      intro I hI
      rw [card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (r-1)] at hI
      rw [sum_insert hj]
      exact jet_drop_add c _ _ hc (jet_drop c _ hc hr hd (hx j)) ih I hI
  simpa only [card_univ, Fintype.card_fin] using aux univ

end Capacity
