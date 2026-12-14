import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choosing the longest affordable row in Theorem 12.1. The row price
uses the logarithm of the full length, so it is monotone in the row length. -/
namespace TensorLimits.WalshDecode
open Filter
open scoped Topology

/-- If the entire table does not fit, maximality gives 1+b at most
the price of the next longer row. This gives a factor two. -/
theorem row_choice_core (A n b : ℕ) (hn : 200 ≤ n) (hfit : A*2^200 ≤ b) :
    ∃ m d : ℕ, 200 ≤ m ∧ m+d=n ∧ A*2^m ≤ b ∧
      (2^d)*(1+b) ≤ (1+b) + 2*A*2^n := by
  let P := fun m : ℕ => A*2^m ≤ b
  let m := Nat.findGreatest P n
  have hm : 200 ≤ m := Nat.le_findGreatest hn hfit
  have hm' : m ≤ n := Nat.findGreatest_le _
  have he : m + (n-m) = n := Nat.add_sub_of_le hm'
  refine ⟨m,n-m,hm,he,Nat.findGreatest_spec (P:=P) hn hfit,?_⟩
  rcases eq_or_lt_of_le hm' with ht|ht
  · simp [ht]
  have hf : ¬ P (m+1) := Nat.findGreatest_is_greatest (show m < m+1 by omega) ht
  have hu : 1+b ≤ A*2^(m+1) := by unfold P at hf; omega
  apply le_trans (Nat.mul_le_mul_left _ hu)
  have hp : (2:ℕ)^m * 2^(n-m) = 2^n := by rw [← pow_add,he]
  rw [pow_succ,← hp]
  exact le_trans (le_of_eq (by ring :
    2^(n-m)*(A*(2^m*2)) = 2*A*(2^m*2^(n-m)))) (Nat.le_add_left _ _)

theorem row_choice (C n b : ℕ) (hc : 0 < C) (hn : 200 ≤ n) (hb : 2^n ≤ b*n^2)
    (hfit : C*2^200*(n.log2+9)^3 ≤ b) :
    ∃ m d : ℕ, 200 ≤ m ∧ m+d=n ∧ C*2^m*(n.log2+9)^3 ≤ b ∧
      (2^d)*(1+b) ≤ (1+b) + 4*C*2^n*(n.log2+9)^3 := by
  let L := (n.log2+9)^3
  have hL : 0 < L := by unfold L; positivity
  have hpos : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb)
  obtain ⟨m,d,hm,he,hp,hq⟩ := row_choice_core (C*L) n b hn
    (by rw [mul_right_comm]; exact hfit)
  refine ⟨m,d,hm,he,?_,?_⟩
  · rw [mul_right_comm]
    exact hp
  · change _ ≤ (1+b)+4*C*2^n*L
    have hlt : 2*(C*L)*2^n < 4*C*2^n*L := by
      rw [show 4*C*2^n*L = 2*(C*L)*2^n + 2*(C*L)*2^n by ring]
      exact Nat.lt_add_of_pos_right (by positivity)
    omega

/-- The precision threshold 2ⁿ/n² eventually dominates the price of
a 200-bit row, uniformly in every admissible budget. -/
theorem eventual_hfit (C : ℕ) : ∃ N : ℕ, 200 ≤ N ∧ ∀ n ≥ N, ∀ b : ℕ,
    2^n ≤ b*n^2 → C*2^200*(n.log2+9)^3 ≤ b := by
  let A := C*2^200*8
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 5 (by norm_num : (1:ℝ) < 2)
  have hu : Tendsto (fun n : ℕ => (A:ℝ)*((n:ℝ)^5/2^n)) atTop (𝓝 0) := by
    simpa using ht.const_mul (A:ℝ)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 200 k,le_max_left _ _,?_⟩
  intro n hn b hb
  have hn' : 0 < n := by omega
  have h₀ : (A:ℝ)*((n:ℝ)^5/2^n) < 1 := hk n (by omega)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h₀
  have h₁ : A*n^5 ≤ 2^n := by exact_mod_cast h₀.le
  have hl : n.log2 ≤ n := (Nat.lt_two_pow_self (n:=n.log2)).le.trans
    (Nat.log2_self_le hn'.ne')
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  apply le_trans _ (h₁.trans hb)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show n.log2+9 ≤ 2*n by omega) 3)))
  unfold A
  exact le_of_eq (by ring)

theorem eventual_row_choice (C : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b : ℕ, 2^n ≤ b*n^2 →
      ∃ m d : ℕ, 200 ≤ m ∧ m+d=n ∧ C*2^m*(n.log2+9)^3 ≤ b ∧
        (2^d)*(1+b) ≤ (1+b) + 4*C*2^n*(n.log2+9)^3 := by
  obtain ⟨N,hN,h⟩ := eventual_hfit C
  exact ⟨N,fun n hn b hb => row_choice C n b hc (hN.trans hn) hb (h n hn b hb)⟩

/-- Apply the row-count estimate to the exact operation count from
the switching construction. The denominator 1+b is cleared. -/
theorem row_gates_from_budget (C n b q d : ℕ) (hq : q ≤ n.log2)
    (hd : (2^d)*(1+b) ≤ (1+b) + 4*C*2^n*(n.log2+9)^3) :
    (q+8 + 256*(q+9)*(q.log2+1+2*(2^d-1)+1) + 1)*(1+b) ≤
      1024*(n.log2+9)*(n.log2.log2+1)*(1+b) + 2048*C*2^n*(n.log2+9)^4 := by
  let L := n.log2+9
  let J := n.log2.log2
  have hj : q.log2 ≤ J := by
    by_cases hz : q = 0
    · simp [hz]
    · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le hz).trans hq)
  have hu : q.log2+1+2*(2^d-1)+1 ≤ J + 2*2^d := by
    have : 0 < 2^d := by positivity
    omega
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 256
    (show q+9 ≤ L by unfold L; omega)) hu
  have hs : q+9 ≤ L := by unfold L; omega
  calc
    _ ≤ (L + 256*L*(J + 2*2^d))*(1+b) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = L*(1+b)+256*L*J*(1+b)+512*L*(2^d*(1+b)) := by ring
    _ ≤ L*(1+b)+256*L*J*(1+b)+512*L*((1+b)+4*C*2^n*L^3) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
    _ ≤ 1024*L*(J+1)*(1+b) + 2048*C*2^n*L^4 := by ring_nf; omega

end TensorLimits.WalshDecode
