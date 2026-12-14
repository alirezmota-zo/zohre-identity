import TensorLimits.Blocks
import Mathlib.Data.Nat.Basic

/-! # From a one-copy saving to vanishing rank density

A single missing term in the square bound suffices for decay. The
threshold may depend on the cube. We take a common threshold only
after restricting to a finite prefix of the catalogue.
-/
namespace TensorLimits.Blocks

lemma cp_powers (B : Base) (m : ℕ) :
    HasCP (B.power m) ((rank B.S)^m) := by
  induction m with
  | zero =>
    rw [Nat.pow_zero (rank B.S)]
    simpa only [Base.power, Rat.one_mul] using
      cp_single (n:=B.d^0) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  | succ m ih =>
    rw [Nat.pow_succ (rank B.S)]
    exact cp_product ih (rank_spec B.S).1 (B.hi (m:=m)) (B.lo (m:=m))

/-- The linear term of the binomial expansion, multiplied through by r. -/
lemma power_saving (r m : ℕ) : m*r^m ≤ r*(r+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Nat.pow_succ,Nat.pow_succ,Nat.mul_succ ((r+1)^m),
      Nat.mul_add,←Nat.mul_assoc m,←Nat.mul_assoc r,Nat.mul_comm (r^m) r]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ih)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ r) m))

lemma decay (B : Base) (h : rank B.S < B.d * B.d) (D : ℕ) :
    ∃ m₀, ∀ m ≥ m₀, D * rank (B.power m) ≤ (B.d^m)*(B.d^m) := by
  let r := max 1 (rank B.S)
  have hr : 0 < r := Nat.le_max_left _ _
  have hs : r+1 ≤ B.d*B.d := by
    have := Nat.mul_le_mul B.two B.two
    unfold r
    omega
  refine ⟨D*r,fun m hm => ?_⟩
  have hpow : rank (B.power m) ≤ r^m :=
    Nat.le_trans ((rank_spec _).2 _ (cp_powers B m))
      (Nat.pow_le_pow_left (Nat.le_max_right _ _) _)
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    _ = D*r*rank (B.power m) := by ac_rfl
    _ ≤ m*r^m := Nat.mul_le_mul hm hpow
    _ ≤ r*(r+1)^m := power_saving r m
    _ ≤ r*(B.d*B.d)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = _ := by rw [Nat.mul_pow]

lemma uniform_decay {C : Catalogue} (h : ∀ i, rank (C i).S < (C i).d * (C i).d) (I D : ℕ) :
    ∃ A, ∀ {N : ℕ} (b : Block C N), b.idx ≤ I → A < b.width →
       D * b.charge ≤ b.square := by
  have one (i : ℕ) :
      ∃ A, ∀ {N : ℕ} (b : Block C N), b.idx = i → A < b.width →
        D * b.charge ≤ b.square := by
    obtain ⟨m₀, hm⟩ := decay (C i) (h i) D
    refine ⟨(C i).d ^ m₀, ?_⟩
    intro n b hi hb
    subst i
    apply hm b.copies
    exact Nat.le_of_not_lt (fun hh => (Nat.not_lt_of_ge
      (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) (C b.idx).two)
        (Nat.le_of_lt hh))) hb)
  induction I with
  | zero =>
    obtain ⟨A, h⟩ := one 0
    exact ⟨A, fun b hi => h b (by omega)⟩
  | succ i ih =>
    obtain ⟨A, h⟩ := one (i+1)
    obtain ⟨B, g⟩ := ih
    refine ⟨A+B, ?_⟩
    intro n b hi hb
    by_cases e : b.idx = i+1
    · exact h b e (by omega)
    · exact g b (by omega) (by omega)

end TensorLimits.Blocks
