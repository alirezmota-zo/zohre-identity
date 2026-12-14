import Geometry.BooleanUpper

/-! # Number of tests for exhaustive Boolean prediction

We count all pairs of a truth table and a circuit description visited
by the three size-restricted searches, including illegal circuits at
each admitted size. The lower test skips sizes that fail its header
bound. The two upper tests need no header check.
-/

namespace TensorLimits.BooleanPrediction
open TensorLimits.Prediction (head wireBits)
open Finset
noncomputable section

private lemma square_dyadic (n : ℕ) : n*n ≤ 2*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 3
    · obtain rfl|rfl|rfl : n=0 ∨ n=1 ∨ n=2 := by omega
      all_goals decide
    rw [pow_succ]
    nlinarith

lemma literal_head {n d s : ℕ} (hn : 2 ≤ n) (hd : d ≤ n.log2) (hs : s ≤ 8*2^d) :
    head n (max 1 s) ≤ 200*2^n := by
  have hn' : n < 2^n := Nat.lt_two_pow_self
  have hdn := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (Nat.log2_self_le (by omega))
  have ht : max 1 s ≤ 8*n := by omega
  have hw : wireBits n (max 1 s) ≤ n+4 := by
    apply (Nat.log2_lt (by omega : n+max 1 s ≠ 0)).mpr
    rw [pow_add]
    omega
  apply (Nat.mul_le_mul ht hw).trans
  have hh := square_dyadic n
  linarith

lemma majority_head {n d s : ℕ} (hl : n.log2 ≤ d) (hd : d ≤ n) (hs : s ≤ 32*2^d/(d+1)) :
    head n (max 1 s) ≤ 200*2^n := by
  have hh := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mp hs
  have hp : d < 2^d := Nat.lt_two_pow_self
  have ht : max 1 s * (d+1) ≤ 32*2^d := by
    rcases le_total 1 s with h|h
    · rwa [max_eq_right h]
    · rw [max_eq_left h,one_mul]; omega
  have hn' := (Nat.lt_log2_self (n:=n)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hl))
  rw [pow_succ] at hn'
  have hw : wireBits n (max 1 s) ≤ d+6 := by
    apply (Nat.log2_lt (by omega : n+max 1 s ≠ 0)).mpr
    rw [pow_add]
    have := Nat.le_mul_of_pos_right s (Nat.succ_pos d)
    omega
  have hdn := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  apply (Nat.mul_le_mul_left (max 1 s) hw).trans
  have ht' := Nat.mul_le_mul_left (max 1 s) (show d+6 ≤ 6*(d+1) by omega)
  rw [mul_left_comm] at ht'
  omega

def lowerDescriptions (n : ℕ) : ℕ :=
  ∑ s : Fin (2^n+1), if head n (max 1 s.val) ≤ 2^n then Fintype.card (Code n s.val) else 0

def upperDescriptions (n r v : ℕ) : ℕ :=
  ∑ s : Fin (r/v+1), Fintype.card (Code n s.val)

def selectorTests (n : ℕ) : ℕ :=
  2^(2^n)*(lowerDescriptions n +
    (∑ d : Fin (n.log2+1), upperDescriptions n (8*2^d.val) 1) +
    ∑ d : Fin (n+1), if n.log2 ≤ d.val then upperDescriptions n (32*2^d.val) (d.val+1) else 0)

private lemma sum_cap {k U : ℕ} {f : Fin (k+1) → ℕ} (h : ∀ i, f i ≤ U) :
    ∑ i, f i ≤ (k+1)*U := by
  simpa using sum_le_sum (s:=univ) (fun i _ => h i)

private lemma one_level {n k : ℕ} {f : Fin (k+1) → ℕ} (h : k ≤ 32*2^n)
    (h' : ∀ i, f i ≤ 2^(2000*2^n)) : ∑ i, f i ≤ 2^(2006*2^n) := by
  have hc : k+1 ≤ 2^(6*2^n) := by
    have hn : n < 2^n := Nat.lt_two_pow_self
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n+6 ≤ 6*2^n))
    rw [pow_add]
    omega
  apply (sum_cap h').trans
  rw [show 2006*2^n = 6*2^n+2000*2^n by omega,pow_add]
  exact Nat.mul_le_mul_right _ hc

private lemma header_cap {n s : ℕ} (h : head n (max 1 s) ≤ 200*2^n) :
    Fintype.card (Code n s) ≤ 2^(2000*2^n) :=
  (count_codes n s).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma lower_work (n : ℕ) : lowerDescriptions n ≤ 2^(2006*2^n) := by
  apply one_level (by omega)
  intro i
  split
  · exact header_cap (by omega)
  · exact Nat.zero_le _

lemma literal_work {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n.log2) :
    upperDescriptions n (8*2^d) 1 ≤ 2^(2006*2^n) := by
  have hl : n.log2 ≤ n :=
    (Nat.lt_two_pow_self (n:=n.log2)).le.trans (Nat.log2_self_le (by omega))
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (hd.trans hl)
  apply one_level (by omega)
  intro i
  exact header_cap (literal_head hn hd (by omega))

lemma majority_work {n d : ℕ} (hl : n.log2 ≤ d) (hd : d ≤ n) :
    upperDescriptions n (32*2^d) (d+1) ≤ 2^(2006*2^n) := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  apply one_level ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ hh))
  intro i
  exact header_cap (majority_head hl hd (Nat.le_of_lt_succ i.isLt))

theorem fibre_work (n : ℕ) (hn : 2 ≤ n) : selectorTests n ≤ 2^(2009*2^n) := by
  have hl : n.log2 ≤ n :=
    (Nat.lt_two_pow_self (n:=n.log2)).le.trans (Nat.log2_self_le (by omega))
  have h₁ := sum_cap (k:=n.log2) (f:=fun d => upperDescriptions n (8*2^d.val) 1)
    (fun i => literal_work hn (Nat.le_of_lt_succ i.isLt))
  have h₂ := sum_cap (k:=n) (U:=2^(2006*2^n))
    (f:=fun d => if n.log2 ≤ d.val then upperDescriptions n (32*2^d.val) (d.val+1) else 0)
    (fun i => by
      dsimp only
      split
      · exact majority_work (by assumption) (Nat.le_of_lt_succ i.isLt)
      · exact Nat.zero_le _)
  have h₃ : 1+(n.log2+1)+(n+1) ≤ 2^(2*2^n) := by
    have hh : n < 2^n := Nat.lt_two_pow_self
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n+2 ≤ 2*2^n))
    rw [pow_add]
    omega
  rw [show 2009*2^n = 2^n+(2*2^n+2006*2^n) by omega,pow_add,pow_add]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_right _ h₃)
  rw [add_mul,add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (lower_work n) h₁) h₂

end

open TensorLimits.Shapes (Input)
open TensorLimits.Tails (hits)
variable {n s : ℕ}

/-- Direct recursive evaluation. The second component counts occurrences
of wires in the recursion tree, without memoization. -/
def measured (C : Code n s) (x : Input n) : ℕ → Wire n s → Bool × ℕ
  | 0, w => (read x (fun _ => false) w,1)
  | _+1, .inl (.inl i) => (x i,1)
  | _+1, .inr b => (b,1)
  | k+1, .inl (.inr i) =>
    let a := measured C x k ((C.1 i).2 false)
    let b := measured C x k ((C.1 i).2 true)
    ((C.1 i).1 a.1 b.1, a.2 + b.2 + 1)

theorem measured_spec (C : Code n s) (x : Input n) (k : ℕ) (w : Wire n s) :
    (measured C x k w).1 = read x (stage C x k) w ∧
    (measured C x k w).2 + 1 ≤ 2^(k+1) := by
  induction k generalizing w with
  | zero => simp [measured,stage]
  | succ k ih =>
    have hp : 2 ≤ 2^(k+1+1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k+1+1)
    rcases w with (i|i)|b
    · exact ⟨rfl,hp⟩
    · obtain ⟨h₀,h₀'⟩ := ih ((C.1 i).2 false)
      obtain ⟨h₁,h₁'⟩ := ih ((C.1 i).2 true)
      simp only [measured,h₀,h₁,read,stage,step,true_and]
      rw [pow_succ]
      omega
    · exact ⟨rfl,hp⟩

def measuredHits (C : Code n s) (T : Input n → Bool) : ℕ × ℕ :=
  ((univ.filter (fun x => T x = (measured C x s C.2).1)).card, ∑ x, (measured C x s C.2).2)

lemma measured_hits (C : Code n s) (T : Input n → Bool) :
    (measuredHits C T).1 = hits (eval C) T ∧ (measuredHits C T).2 ≤ 2^n*2^(s+1) := by
  constructor
  · simp only [measuredHits,hits,eval,(measured_spec C _ _ _).1]
  · have h (x : Input n) : (measured C x s C.2).2 ≤ 2^(s+1) :=
      (Nat.le_succ _).trans (measured_spec C _ _ _).2
    simpa [Input] using sum_le_sum (s:=univ) (fun x _ => h x)

/-- Exponential work bound in wire visits. This counts all address
evaluations. It does not charge enumerating descriptions or bit arithmetic. -/
theorem selector_evaluations (n : ℕ) (hn : 2 ≤ n) :
    ∃ V : ℕ, selectorTests n * V ≤ 2^(2043*2^n) ∧
      ∀ s ≤ 32*2^n, ∀ (C : Code n s) (T : Input n → Bool),
        (measuredHits C T).1 = hits (eval C) T ∧ (measuredHits C T).2 ≤ V := by
  refine ⟨2^n*2^(32*2^n+1),?_,fun s hs C T => ?_⟩
  · apply (Nat.mul_le_mul_right _ (fibre_work n hn)).trans
    rw [←pow_add,←pow_add]
    have : n < 2^n := Nat.lt_two_pow_self
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · obtain ⟨h,h'⟩ := measured_hits C T
    exact ⟨h,h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩


lemma words_length {α : Type} [DecidableEq α] (l : List α) :
    (words l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [words,ih,pow_succ,mul_two]

lemma candidate_count (n : ℕ) :
    (words (words (List.finRange n))).length = 2^(2^n) := by
  rw [words_length,words_length,List.length_finRange]

/-- All sizes admitted by the three integer tests lie within the
common range used for the evaluator. -/
lemma tested_size (n s : ℕ) (hn : 2 ≤ n)
    (h : s < 2^n+1 ∨ (∃ d ≤ n.log2, s < (8*2^d)/1+1) ∨
      ∃ d ≤ n, s < (32*2^d)/(d+1)+1) : s ≤ 32*2^n := by
  rcases h with h|⟨d,hd,h⟩|⟨d,hd,h⟩
  · omega
  · have hl : n.log2 ≤ n :=
      (Nat.lt_two_pow_self (n:=n.log2)).le.trans (Nat.log2_self_le (by omega))
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (hd.trans hl)
    omega
  · exact (Nat.le_of_lt_succ h).trans ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)))

end TensorLimits.BooleanPrediction
