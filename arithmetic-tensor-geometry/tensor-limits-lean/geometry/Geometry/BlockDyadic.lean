import Geometry.BlockTheorem
import Geometry.ControlledSlots

/-! # An explicit full dyadic catalogue, with no rank hypothesis -/
namespace TensorLimits.Blocks
variable {C : Catalogue} {N : ℕ}

theorem volume_from_zero {J : Nat} (bs : List (Block C N))
    (ordered : bs.Pairwise fun x y => x.idx < y.idx)
    (start : ∀ b ∈ bs, J ≤ b.idx)
    (slot : ∀ b ∈ bs, 2^(b.idx+1) * b.width ≤ N) :
    2^J * mass Block.width bs ≤ N := by
  induction bs generalizing J with
  | nil => simp [mass]
  | cons b bs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ordered
    have hx := ih (J:=b.idx+1) rest first (fun a ha => slot a (by simp [ha]))
    have hy := slot b (by simp)
    have hp := Nat.pow_le_pow_right (n:=2) (by decide)
      (show J+1 ≤ b.idx+1 from Nat.succ_le_succ (start b (by simp)))
    rw [Nat.pow_succ] at hp
    have hu := Nat.le_trans (Nat.mul_le_mul_right b.width hp) hy
    have hv := Nat.le_trans (Nat.mul_le_mul_right (mass Block.width bs) hp) hx
    rw [Nat.mul_right_comm] at hu hv
    rw [mass, Nat.mul_add]; omega

theorem dyadic_zero
    (bs : ∀ n, List (Block C (2^n)))
    (ordered : ∀ n, (bs n).Pairwise fun x y => x.idx < y.idx)
    (slot : ∀ n b, b ∈ bs n → 2^(b.idx+1) * b.width ≤ 2^n) :
    Subquadratic (fun n => 2^n) (fun n => rank (assemble (bs n))) := by
  have cap (n : Nat) : mass Block.width (bs n) ≤ 2^n := by
    simpa using volume_from_zero (J:=0) (bs n) (ordered n) (fun _ _ => Nat.zero_le _) (slot n)
  refine theorem_2_2 (side:=fun n => 2^n) bs ?_ ?_ ?_
  · exact ⟨1,0, fun n _ => by simpa using power_mass_le (bs n) (cap n)⟩
  · intro t
    refine ⟨t,0, ?_⟩
    intro n _
    refine Nat.le_trans (mass_bound (xs:=bs n) (Block.tail t) Block.width t (2^n) ?_)
        (Nat.mul_le_mul_left _ (cap n))
    intro b hb
    unfold Block.tail
    split
    · rename_i hi
      have hi' : t ≤ 2^(b.idx+1) := Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_of_lt hi))
        (Nat.le_of_lt Nat.lt_two_pow_self)
      unfold Block.square; rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ hi') (slot n b hb))
    · simp
  · intro A t
    refine ⟨t*A, ?_⟩
    intro n hn
    refine Nat.le_trans (mass_bound (xs:=bs n) (Block.small A) Block.width t (2^n) ?_)
        (Nat.mul_le_mul_left _ (cap n))
    intro b _
    unfold Block.small
    split
    · rename_i hi
      unfold Block.square; rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left t hi)
        (Nat.le_trans hn (Nat.le_of_lt Nat.lt_two_pow_self)))
    · simp



end TensorLimits.Blocks

namespace TensorLimits.Controlled
open TensorLimits.Blocks TensorLimits.Persistence
open TensorLimits.Catalogue (side fits)

theorem layout_order {j n : ℕ} (C : Blocks.Catalogue) (h : j ≤ n) :
    (layout C h).Pairwise fun x y => x.idx < y.idx := by
  rw [layout,List.pairwise_map,List.pairwise_iff_getElem]
  intro i k hi hk hik
  simpa [tile] using hik

theorem layout_slot {j n : ℕ} (C : Blocks.Catalogue) (h : j ≤ n)
    (b : Block C (2^n)) (hb : b ∈ layout C h) : 2^(b.idx+1)*b.width ≤ 2^n := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  let t := i.castLE h
  apply (Nat.mul_le_mul_left (2^(t.val+1)) (fits t (C t.val).d)).trans
  rw [side,←pow_add,show t.val+1+(n-(t.val+1)) = n by omega]

theorem any_prefix (C : Blocks.Catalogue) (s : ℕ → ℕ) (hs : ∀ n, s n ≤ n) :
    Subquadratic (fun n => 2^n) (fun n => rank (array C (hs n))) :=
  dyadic_zero (fun n => layout C (hs n)) (fun _ => layout_order C _) (fun _ => layout_slot C _)

def exhaustive (n : ℕ) := array listBase (le_refl n)

theorem exhaustive_full : FullSlots exhaustive :=
  full listBase complete id (fun _ => le_rfl) (fun j _ => ⟨j,fun _ h => h⟩)

theorem exhaustive_binary (n : ℕ) : Binary (exhaustive n) := binary_array _ valid _

theorem exhaustive_rank :
    Subquadratic (fun n => 2^n) (fun n => rank (exhaustive n)) :=
  any_prefix listBase id (fun _ => le_rfl)

theorem exhaustive_upper :
    ∀ t, ∃ n₀, ∀ n ≥ n₀, ∃ M, t * M ≤ 2^n * 2^n ∧ ∀ q, ExactReading (exhaustive n) q M :=
  subquadratic_reading _ exhaustive_binary exhaustive_rank

theorem controlled_subquadratic :
    Subquadratic (fun n => 2^n) (fun n => rank (family n)) :=
  any_prefix listBase stage stage_le

theorem exhaustive_window {mode : Mode} (test : FiniteTest mode) :
    Subquadratic (fun n => 2^n) (fun n => rank (exhaustive n)) ∧
      ∀ u v, Below u v → ∃ n₀, ∀ n ≥ n₀, ∀ q : ℕ, 0 < q →
        Coupled mode (exhaustive n) q 0 (rank (exhaustive n)) ∧
        ∀ b M, Coupled mode (exhaustive n) q b M →
          2^(u*n)*(q+3*n)^v ≤ (M*(q+3*n+b))^v := by
  refine ⟨exhaustive_rank,?_⟩
  intro u v hu
  have hd := delayed_of_full exhaustive_full
  obtain ⟨n₁,hnz⟩ := delayed_nonzero hd
  obtain ⟨n₂,hp⟩ := coupled_persistence test hd hu
  refine ⟨n₁+n₂,?_⟩
  intro i hi q hq
  exact ⟨exact_coupled mode (binary_exact_rank _ (exhaustive_binary i) (hnz i (by omega)) q),
    fun b M => hp i (by omega) q b M hq⟩

end TensorLimits.Controlled

namespace TensorLimits.Blocks

theorem theorem_2_2_exact {C : Catalogue} (bs : ∀ n, List (Block C (2^n)))
    (sumBound : ∃ K n₀, ∀ n ≥ n₀, mass Block.square (bs n) ≤ K * (2^n * 2^n))
    (tight : Tight (fun n => 2^n) bs)
    (bounded : ∀ A, Subquadratic (fun n => 2^n) (fun n => mass (Block.small A) (bs n)))
    (binary : ∀ n, Binary (assemble (bs n))) :
    ∀ t, ∃ n₀, ∀ n ≥ n₀, ∃ M, t*M ≤ 2^n * 2^n ∧
      ∀ q, ExactReading (assemble (bs n)) q M :=
  subquadratic_reading _ binary (theorem_2_2 bs sumBound tight bounded)

end TensorLimits.Blocks
