import WordSymmetry
import Mathlib.Tactic.Abel

/-! Pair counts for uniformly sampled coefficients over a finite abelian group. -/
noncomputable section
namespace Twelve
open Finset
variable {v : ℕ} {G : Type} [AddCommGroup G]

theorem hash_add (h u : Coeff v G) (z : Word v) :
    hashWord (h+u) z = hashWord h z + hashWord u z := by
  unfold hashWord
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases hi : z i <;> simp [hi]

theorem hash_difference {z y : Word v} (hne : z ≠ y) (g : G) :
    ∃ u : Coeff v G, hashWord u z - hashWord u y = g := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  let u := fun i => if i = j then (if z j then g else -g) else 0
  have he (x : Word v) : hashWord u x = if x j then u j else 0 := by
    apply sum_eq_single j
    · intro i _ hi
      simp [u,hi]
    · simp
  refine ⟨u,?_⟩
  rw [he,he]
  by_cases hz : z j <;> by_cases hy : y j <;> simp_all [u]

def collisions (G : Type) [Fintype G] [AddCommGroup G] [DecidableEq G] (z y : Word v) : ℝ :=
  ∑ h : Coeff v G, if hashWord h z = hashWord h y then (1:ℝ) else 0

theorem collision_count (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    {z y : Word v} (hne : z ≠ y) :
    (Fintype.card G:ℝ)*collisions G z y = Fintype.card (Coeff v G) := by
  let d := fun h : Coeff v G => hashWord h z - hashWord h y
  have hc (g : G) : (∑ h, if d h = g then (1:ℝ) else 0) = collisions G z y := by
    obtain ⟨u,hu⟩ := hash_difference hne g
    let e : Equiv.Perm (Coeff v G) := ⟨fun h => h+u, fun h => h-u,
      fun h => add_sub_cancel_right h u, fun h => sub_add_cancel h u⟩
    have he (h : Coeff v G) : d (e h) = d h + g := by
      change hashWord (h+u) z - hashWord (h+u) y = _ + g
      rw [hash_add,hash_add,← hu]
      unfold d
      abel
    rw [← Equiv.sum_comp e (fun h => if d h = g then (1:ℝ) else 0)]
    unfold collisions
    refine sum_congr rfl fun h _ => ?_
    rw [he]
    simp [d, sub_eq_zero]
  calc
    _ = ∑ _g : G, collisions G z y := by simp
    _ = ∑ g : G, ∑ h, if d h = g then (1:ℝ) else 0 := sum_congr rfl fun g _ => (hc g).symm
    _ = _ := by rw [sum_comm]; simp

theorem count_pairs (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (v : ℕ) :
    (∑ p : Coeff v G × G, (fibre hashWord p.1 p.2)^2) =
      ∑ z : Word v, ∑ y : Word v, collisions G z y := by
  rw [Fintype.sum_prod_type]
  have hh (h : Coeff v G) :
      (∑ g, (fibre hashWord h g)^2) =
        ∑ z, ∑ y, if hashWord h z = hashWord h y then (1:ℝ) else 0 := by
    simp only [fibre, pow_two, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp [eq_comm]
  simp_rw [hh]
  rw [sum_comm]
  exact sum_congr rfl (fun z _ => sum_comm)

theorem second_moment (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℝ}
    (card : (Fintype.card (Word v):ℝ) = Fintype.card G * r) :
    (∑ p : Coeff v G × G, (fibre hashWord p.1 p.2)^2) ≤
      (Fintype.card (Coeff v G):ℝ) * Fintype.card G * (r^2+r) := by
  classical
  let M : ℝ := Fintype.card (Coeff v G)
  let A : ℝ := Fintype.card G
  have ha : 0 < A := by unfold A; positivity
  have bound (z y : Word v) : A * collisions G z y ≤ M + (if y = z then A * M else 0) := by
    by_cases h : y = z
    · subst y
      rw [if_pos rfl, show collisions G z z = M by simp [collisions,M]]
      exact le_add_of_nonneg_left (by unfold M; positivity)
    · rw [if_neg h, add_zero]
      exact (collision_count G (Ne.symm h)).le
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [count_pairs, mul_sum]
  calc
    _ ≤ ∑ _z : Word v, ((Fintype.card (Word v):ℝ)*M + A*M) := by
      apply sum_le_sum
      intro z _
      rw [mul_sum]
      exact (sum_le_sum (fun y _ => bound z y)).trans_eq (by simp [sum_add_distrib])
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,card]
      unfold A M
      ring

#print axioms hash_add
#print axioms hash_difference
#print axioms collision_count
#print axioms count_pairs
#print axioms second_moment

end Twelve
