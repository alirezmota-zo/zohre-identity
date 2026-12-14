import TensorLimits.Blocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

/-! # Saving a product by omitting a zero line -/
namespace TensorLimits.Blocks
open Finset

lemma cp_index {n : ℕ} {ι : Type} (s : Finset ι) (x y z : ι → Fin n → ℚ) :
    HasCP (fun i j k => ∑ u ∈ s, x u i * y u j * z u k) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.card_empty]; exact HasCP.nil
  | insert u s hu ih =>
    simp only [sum_insert hu,card_insert_of_notMem hu]
    exact HasCP.cons _ _ _ ih

theorem missing_line {n : ℕ} (T : Cube n) (a b : Fin n) (h : ∀ k, T a b k = 0) :
    rank T < n*n := by
  let S := (univ : Finset (Fin n × Fin n)).erase (a,b)
  let X := fun (u : Fin n × Fin n) (i : Fin n) => if u.1 = i then (1:ℚ) else 0
  let Y := fun (u : Fin n × Fin n) (j : Fin n) => if u.2 = j then (1:ℚ) else 0
  let Z := fun (u : Fin n × Fin n) => T u.1 u.2
  have he : (fun i j k => ∑ u ∈ S, X u i * Y u j * Z u k) = T := by
    funext i j k
    rw [sum_eq_single (i,j)]
    · simp [X,Y,Z]
    · intro u _ hu
      by_cases hi : u.1 = i
      · have hj : u.2 ≠ j := fun hj => hu (Prod.ext hi hj)
        simp [Y,hj]
      · simp [X,hi]
    · intro hj
      have hij : (i,j) = (a,b) := by simpa [S] using hj
      simp [Z,hij,h k]
  have hc := cp_index S X Y Z
  rw [he] at hc
  apply lt_of_le_of_lt ((rank_spec T).2 _ hc)
  have ht := card_erase_lt_of_mem (mem_univ (a,b))
  simpa [S] using ht

end TensorLimits.Blocks
