import TensorLimits.Depth
import TensorLimits.LocalRatios
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Local normalization of a product table from Corollary 9.4.
A pivot in each nonzero row divides every entry over ℤ_(2). Multiplying
the pivot product by 2^r produces a local scalar by a single instance
of the joint depth condition.
-/

namespace TensorLimits.Normalize

open Depth
open scoped BigOperators

private theorem prime_two : LocalRatios.Prime 2 := by
  refine ⟨by decide,?_⟩
  intro x y h
  by_cases hx : 2 ∣ x
  · exact Or.inl hx
  right
  have hm : x%2 = 1 := by omega
  have hg := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod, hm] at hg
  omega

theorem local_iff {x : ℚ} : Local x ↔ LocalRatios.Integral 2 x := by
  constructor
  · rintro ⟨a,d,hd,he⟩
    exact ⟨a,d,by omega,he⟩
  · rintro ⟨a,d,hd,he⟩
    exact ⟨a,d,by omega,he⟩

theorem residue (x : ℚ) (hx : Local x) :
    ∃ (b : Bool) (z : ℚ), Local z ∧ x = (if b then 1 else 0) + 2*z := by
  obtain ⟨i,hi,z,hz,he⟩ := LocalRatios.Integral.residue prime_two (local_iff.mp hx)
  have hh : i < 2 := List.mem_range.mp hi
  rcases (show i = 0 ∨ i = 1 by omega) with h|h
  · refine ⟨false,z,local_iff.mpr hz,?_⟩
    simpa [h] using he
  · refine ⟨true,z,local_iff.mpr hz,?_⟩
    simp [h] at he
    simp only [if_true]
    rw [← he]
    ring

theorem compare (x y : ℚ) : Local (x/y) ∨ Local (y/x) := by
  rcases LocalRatios.integral_or_inverse prime_two (x/y) with h|⟨t,ht,he⟩
  · exact Or.inl (local_iff.mpr h)
  right
  have he' : (x/y)*(2*t) = 1 := by simpa using he
  have hh : y/x = 2*t := by
    rw [← inv_div]
    exact inv_eq_of_mul_eq_one_right he'
  rw [hh]
  exact Local.two.mul (local_iff.mpr ht)

theorem pivot_aux {N : ℕ} (v : Fin N → ℚ) (j : Fin N) (hj : v j ≠ 0)
    (s : Finset (Fin N)) :
    ∃ p, v p ≠ 0 ∧ ∀ a ∈ s, Local (v a / v p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨j,hj,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p,hp,hl⟩ := ih
    by_cases h : Local (v a / v p)
    · refine ⟨p,hp,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact h
      · exact hl _ hb
    have ha : v a ≠ 0 := fun he => h (by rw [he,zero_div]; exact Local.zero)
    have hc := (compare (v a) (v p)).resolve_left h
    refine ⟨a,ha,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [div_self ha]; exact Local.one
    · have he : v b / v a = v b / v p * (v p / v a) := by field_simp
      rw [he]
      exact (hl _ hb).mul hc

theorem normalize_local {k N r : ℕ} (hk : 0 < k) (u : Fin k → Fin N → ℚ)
    (h : ∀ a : Fin k → Fin N, Local ((2:ℚ)^r * ∏ i, u i (a i))) :
    ∃ v : Fin k → Fin N → ℚ, (∀ i a, Local (v i a)) ∧
      ∀ a : Fin k → Fin N, ∏ i, v i (a i) = (2:ℚ)^r * ∏ i, u i (a i) := by
  let i₀ : Fin k := ⟨0,hk⟩
  by_cases all : ∀ i, ∃ j, u i j ≠ 0
  · have hrow : ∀ i, ∃ p, u i p ≠ 0 ∧ ∀ a, Local (u i a / u i p) := by
      intro i
      obtain ⟨j,hj⟩ := all i
      obtain ⟨p,hp,hl⟩ := pivot_aux (u i) j hj Finset.univ
      exact ⟨p,hp,fun a => hl a (Finset.mem_univ _)⟩
    choose p hp hl using hrow
    let C := (2:ℚ)^r * ∏ i, u i (p i)
    let c : Fin k → ℚ := fun i => if i = i₀ then C else 1
    have hc : ∀ i, Local (c i) := by
      intro i
      dsimp only [c]
      split
      · exact h p
      · exact Local.one
    refine ⟨fun i a => c i * (u i a / u i (p i)),fun i a => (hc i).mul (hl i a),?_⟩
    intro a
    have hprod : (∏ i, c i) = C := by simp [c]
    have hp' : (∏ i, u i (p i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
    rw [Finset.prod_mul_distrib,hprod,Finset.prod_div_distrib]
    unfold C
    field_simp
  · obtain ⟨i,hi⟩ := not_forall.mp all
    have hz : ∀ a, u i a = 0 := by
      intro a
      exact Classical.byContradiction (fun ha => hi ⟨a,ha⟩)
    refine ⟨fun _ _ => 0,fun _ _ => Local.zero,?_⟩
    intro a
    have he : (∏ j, u j (a j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hz (a i))
    rw [he,mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) rfl

theorem normalize {k N r : ℕ} (hk : 0 < k) (_hN : 0 < N)
    (u : Fin k → Fin N → ℚ)
    (h : ∀ a : Fin k → Fin N, Local ((2:ℚ)^r * ∏ i, u i (a i))) :
    ∃ (mask : Fin k → Fin N → Bool) (z : Fin k → Fin N → ℚ),
      (∀ i a, Local (z i a)) ∧ ∀ a : Fin k → Fin N,
      ∏ i, u i (a i) = ((2:ℚ)^r)⁻¹ * ∏ i, ((if mask i (a i) then 1 else 0) + 2*z i (a i)) := by
  obtain ⟨v,hv,he⟩ := normalize_local hk u h
  choose mask z hz hh using fun i a => residue (v i a) (hv i a)
  refine ⟨mask,z,hz,?_⟩
  intro a
  have hp : (2:ℚ)^r ≠ 0 := pow_ne_zero _ (by decide)
  simp only [← hh,he,inv_mul_cancel_left₀ hp]
end TensorLimits.Normalize
