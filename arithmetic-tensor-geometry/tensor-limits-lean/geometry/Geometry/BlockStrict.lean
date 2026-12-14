import Geometry.BlockFunctional
import Geometry.BlockSlice
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # A direct strict rank saving over the rationals

Choose one slice with no zero rows. Project all the other slices onto
the kernel of a common functional by subtracting row-dependent multiples
of that slice. The subtracted multiples cost no additional terms. -/
namespace TensorLimits.Blocks
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem project_rows (T : Cube n) (a : Fin n) (t : Fin n → ℚ)
    (h : ∀ j, (∑ k, t k * T a j k) ≠ 0) :
    rank T ≤ n+(n-1)*(n-1) := by
  let f := fun i j => ∑ k, t k * T i j k
  have hf (j : Fin n) : f a j ≠ 0 := h j
  let c := fun i j => f i j / f a j
  let R := fun i j k => T i j k - c i j * T a j k
  have ha (j k : Fin n) : R a j k = 0 := by simp [R,c,hf]
  have hr (i j : Fin n) : ∑ k, t k * R i j k = 0 := by
    simp only [R,mul_sub,Finset.sum_sub_distrib,
      mul_left_comm (t _) (c i j),←Finset.mul_sum]
    change f i j - c i j * f a j = 0
    simp [c,div_mul_cancel₀ _ (hf j)]
  obtain ⟨b,hb⟩ : ∃ b, t b ≠ 0 := by
    by_contra! he
    exact h a (by simp [he])
  let X := fun u i : Fin n => c i u
  let Y := fun u j : Fin n => if j = u then (1:ℚ) else 0
  let Z := fun u k : Fin n => T a u k
  let S := (univ.erase a) ×ˢ (univ.erase b)
  let P := fun p : Fin n × Fin n => fun i => if i = p.1 then (1:ℚ) else 0
  let Q := fun p : Fin n × Fin n => fun j => R p.1 j p.2
  let V := fun p : Fin n × Fin n => fun k =>
    (if k = p.2 then (1:ℚ) else 0) - (if k = b then t p.2 / t b else 0)
  have h1 (i j k : Fin n) : (∑ u, X u i * Y u j * Z u k) = c i j * T a j k := by
    simp [X,Y,Z,mul_ite,ite_mul]
  have h2 (i j k : Fin n) : (∑ p ∈ S, P p i * Q p j * V p k) = R i j k := by
    unfold S
    rw [Finset.sum_product]
    have hi (u : Fin n) :
        (∑ v ∈ univ.erase b, P (u,v) i * Q (u,v) j * V (u,v) k) =
          if i = u then R u j k else 0 := by
      by_cases e : i = u
      · simp only [P,Q,V,e,if_true,one_mul]
        exact functional_pivot t b hb _ (hr u j) k
      · simp [P,e]
    simp_rw [hi]
    by_cases e : i = a
    · subst i
      rw [ha]
      apply sum_eq_zero
      intro u hu
      exact if_neg (Ne.symm (mem_erase.mp hu).1)
    · simp [e]
  have hc := cp_add (cp_index univ X Y Z) (cp_index S P Q V)
  have hid : (fun i j k => (∑ u, X u i * Y u j * Z u k) +
      (∑ p ∈ S, P p i * Q p j * V p k)) = T := by
    funext i j k
    rw [h1,h2]
    unfold R; ring
  rw [hid] at hc
  apply (rank_spec _).2
  simpa only [S,card_product,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] using hc

theorem strict_rank (T : Cube n) (hn : 2 ≤ n) : rank T < n*n := by
  let a : Fin n := ⟨0,by omega⟩
  by_cases h : ∀ j, ∃ k, T a j k ≠ 0
  · obtain ⟨t,ht⟩ := simultaneous_functional (T a) h
    have hh := project_rows T a t ht
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
    apply lt_of_le_of_lt hh
    rw [hm,show 2+m-1=m+1 by omega]
    nlinarith
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact missing_line T a j hj

end
end TensorLimits.Blocks
