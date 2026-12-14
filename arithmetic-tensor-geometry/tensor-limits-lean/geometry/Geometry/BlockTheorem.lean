import Geometry.BlockStrict
import Geometry.BlockDecay
import TensorLimits.Persistence

/-! # Theorem 2.2 without the external universal exponent

For each fixed base the strict saving compounds under products. A finite
initial segment of the catalogue therefore has a common size threshold.
No numerical bound on the asymptotic rank exponent is required. -/
namespace TensorLimits.Blocks
variable {C : Catalogue}

theorem uniform_strict (I D : ℕ) :
    ∃ A, ∀ {N : ℕ} (b : Block C N), b.idx ≤ I → A < b.width →
      D*b.charge ≤ b.square :=
  uniform_decay (C:=C) (fun i => strict_rank _ (C i).two) I D

theorem theorem_2_2
    {side : Nat → Nat} (bs : ∀ n, List (Block C (side n)))
    (sumBound : ∃ K n₀, ∀ n ≥ n₀,
       mass Block.square (bs n) ≤ K * (side n * side n))
    (tight : Tight side bs)
    (bounded : ∀ A, Subquadratic side (fun n => mass (Block.small A) (bs n))) :
    Subquadratic side (fun n => rank (assemble (bs n))) := by
  intro t
  obtain ⟨k, n₁, h₁⟩ := sumBound
  let K := k+1
  let D := K*(3*t)
  obtain ⟨I, n₂, h₂⟩ := tight (3*t)
  obtain ⟨A, hA⟩ := uniform_strict (C:=C) I D
  obtain ⟨n₃, h₃⟩ := bounded A (3*t)
  refine ⟨n₁+n₂+n₃, ?_⟩
  intro n hn
  have u : D * mass (Block.tail I) (bs n) ≤ K * (side n * side n) := by
    rw [show D = K*(3*t) from rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (h₂ n (by omega))
  have v : D * mass (Block.small A) (bs n) ≤ K * (side n * side n) := by
    rw [show D = K*(3*t) from rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (h₃ n (by omega))
  have w := Nat.le_trans (h₁ n (by omega)) (Nat.mul_le_mul_right
    (side n * side n) (show k ≤ K by exact Nat.le_succ k))
  have ha := Nat.le_trans (Nat.mul_le_mul_left D (rank_assemble (bs n)))
      (split_mass (bs n) (I:=I) (A:=A) hA)
  apply Nat.le_of_mul_le_mul_left (c:=3*K) _ (by exact Nat.mul_pos (by decide) (Nat.succ_pos _))
  rw [show 3*K*(t*rank (assemble (bs n))) = D * rank (assemble (bs n)) by
    unfold D; ac_rfl, Nat.mul_assoc 3 K]
  omega



theorem dyadic_direct
    (bs : ∀ n, List (Block C (2^n)))
    (ordered : ∀ n, (bs n).Pairwise fun x y => x.idx < y.idx)
    (start : ∀ n b, b ∈ bs n → 0 < b.idx)
    (slot : ∀ n b, b ∈ bs n → 2^b.idx * b.width ≤ 2^n) :
    Subquadratic (fun n => 2^n) (fun n => rank (assemble (bs n))) := by
  have cap (n : Nat) : mass Block.width (bs n) ≤ 2^n := by
    simpa using dyadic_volume (bs n) (ordered n) (start n) (slot n)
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
      have hi' : t ≤ 2^b.idx := Nat.le_trans (Nat.le_of_lt hi)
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



theorem strict_escape
    {p q u v : Nat} (hp : p > 0) (hv : v > 0) (I : Nat) :
    ∃ N₀, ∀ N ≥ N₀, ∀ b : Block C N, Witness p q u v N b → I < b.idx := by
  obtain ⟨A, hA⟩ := uniform_strict (C:=C) I (2*q*u*u+1)
  refine ⟨2*q*u*A+1, ?_⟩
  intro M hM b hw
  apply Nat.lt_of_not_ge
  intro hi
  have hs : A < b.width := by
    have hm : M ≤ p*v*M := by
      simpa using Nat.mul_le_mul_right M (show 1 ≤ p*v from Nat.mul_pos hp hv)
    apply Nat.lt_of_not_ge
    intro ha
    have := Nat.le_trans (Nat.le_trans hm hw.1) (Nat.mul_le_mul_left (2*q*u) ha)
    omega
  have eu := hA b hi hs
  have hl : b.square ≤ 2*q*u*u*b.charge := by
    have h' : 1*b.square ≤ p*v*v*b.square :=
      Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hp hv) hv)
    exact Nat.le_trans (by simpa using h') hw.2
  have hpos : 0 < b.square := Nat.mul_pos b.width_pos b.width_pos
  rw [Nat.add_mul, Nat.one_mul] at eu
  have hz : b.charge = 0 := by omega
  rw [hz, Nat.mul_zero] at hl
  omega



theorem dyadic_cost_direct
    (bs : ∀ n, List (Block C (2^n)))
    (ordered : ∀ n, (bs n).Pairwise fun x y => x.idx < y.idx)
    (start : ∀ n b, b ∈ bs n → 0 < b.idx)
    (slot : ∀ n b, b ∈ bs n → 2^b.idx * b.width ≤ 2^n)
    (binary : ∀ n, Binary (assemble (bs n))) :
    ∀ t, ∃ n₀, ∀ n ≥ n₀, ∃ M, t*M ≤ 2^n * 2^n ∧
      ∀ q, ExactReading (assemble (bs n)) q M :=
  subquadratic_reading _ binary (dyadic_direct bs ordered start slot)



theorem theorem_2_2_witness {p q u v : ℕ} (hp : p > 0) (hv : v > 0) (I : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ bs : List (Block C N),
      v * mass Block.width bs ≤ u * N → p*(N*N) ≤ q * rank (assemble bs) →
      ∃ b ∈ bs, Witness p q u v N b ∧ I < b.idx := by
  obtain ⟨N₀,h⟩ := strict_escape (C:=C) (q:=q) (u:=u) hp hv I
  refine ⟨N₀+1,?_⟩
  intro N hN bs hv' hr
  obtain ⟨b,hb,hw⟩ := witness_of_quadratic bs hp (by omega) hv' hr
  exact ⟨b,hb,hw,h N (by omega) b hw⟩

end TensorLimits.Blocks

namespace TensorLimits.Persistence
open TensorLimits.Blocks

theorem dyadic_test_only {C : Catalogue} {mode : Mode}
    (test : FiniteTest mode)
    (bs : ∀ n, List (Block C (2^n)))
    (ordered : ∀ n, (bs n).Pairwise fun x y => x.idx < y.idx)
    (start : ∀ n b, b ∈ bs n → 0 < b.idx)
    (slot : ∀ n b, b ∈ bs n → 2^b.idx * b.width ≤ 2^n)
    (binary : ∀ n, Binary (assemble (bs n)))
    (full : FullSlots (fun n => assemble (bs n))) :
    Subquadratic (fun n => 2^n) (fun n => rank (assemble (bs n))) ∧
      ∀ u v, Below u v → ∃ n₀, ∀ n ≥ n₀, ∀ q : Nat, 0 < q →
        Coupled mode (assemble (bs n)) q 0 (rank (assemble (bs n))) ∧
        ∀ b M, Coupled mode (assemble (bs n)) q b M →
          2^(u*n)*(q+3*n)^v ≤ (M*(q+3*n+b))^v := by
  refine ⟨dyadic_direct bs ordered start slot, ?_⟩
  intro u v hu
  have hd := delayed_of_full full
  obtain ⟨n₁,hnz⟩ := delayed_nonzero hd
  obtain ⟨n₂,hp⟩ := coupled_persistence test hd hu
  refine ⟨n₁+n₂,?_⟩
  intro i hi q hq
  exact ⟨exact_coupled mode (binary_exact_rank _ (binary i) (hnz i (by omega)) q),
    fun b M => hp i (by omega) q b M hq⟩

end TensorLimits.Persistence
