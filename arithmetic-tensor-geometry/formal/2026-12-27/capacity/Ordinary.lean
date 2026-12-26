import TwelveBudget

/-! Ordinary radix addresses on all sites except the first.
This gives the small-k branch of the twelve-product corollary directly. -/
namespace Twelve
open Finset Descending

variable {N k : ℕ}

def radix (x : Fin k → Fin N) : ℕ := ∑ i, N ^ i.val * (x i).val

theorem radix_step (x : Fin (k+1) → Fin N) :
    radix x = (x 0).val + N * radix (fun i : Fin k => x i.succ) := by
  unfold radix
  rw [Fin.sum_univ_succ, mul_sum]
  simp [pow_succ', mul_assoc]

theorem radix_lt (x : Fin k → Fin N) : radix x < N^k := by
  induction k with
  | zero => simp [radix]
  | succ k ih =>
    rw [radix_step,pow_succ']
    have h := Nat.mul_le_mul_left N (ih (fun i => x i.succ))
    rw [Nat.mul_succ] at h
    have h0 := (x 0).isLt
    omega

theorem radix_injective : Function.Injective (radix (N:=N) (k:=k)) := by
  induction k with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro x y he
    rw [radix_step,radix_step] at he
    have h := congrArg (fun z => z % N) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 0).isLt,
      Nat.mod_eq_of_lt (y 0).isLt] at h
    rw [h] at he
    have ht := ih (Nat.mul_left_cancel (Nat.zero_lt_of_lt (x 0).isLt)
      (Nat.add_left_cancel he))
    funext i
    exact Fin.cases (Fin.ext h) (fun j => congrFun ht j) i

theorem separating_site {I S Z : Type} [Fintype I] [Fintype S] [Fintype Z] [DecidableEq Z]
    (x : I → S → Z) (a : I → ℕ) (m : ℕ) (s : S)
    (hi : Function.Injective (fun i : {i // a i = m} => x i.val s)) :
    (incidence x a m).rank = Fintype.card {i // a i = m} := by
  classical
  apply LinearIndependent.rank_matrix
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrFun hc (s,x i.val s)
  have eq (j : {i // a i = m}) : x i.val s = x j.val s ↔ i = j := hi.eq_iff
  simpa [sum_apply, Matrix.row, incidence, eq] using h

def ordinary (N k f : ℕ) :
    Address (fun (x : Fin (k+1) → Fin N) s => x s) (N^k) f where
  A := Fin.cons (fun _ => 0) (fun i z => ((N ^ i.val * z.val : ℕ) : ℤ))
  C := univ
  a := fun x => radix (fun i : Fin k => x i.succ)
  marked := fun _ => True
  add := by
    intro x
    rw [Fin.sum_univ_succ]
    simp [radix]
  range := fun _ => radix_lt _
  rank := by
    intro m _ _
    apply separating_site _ _ _ ⟨0, mem_univ _⟩
    intro x y he
    have ht := radix_injective (x.property.trans y.property.symm)
    apply Subtype.ext
    funext i
    exact Fin.cases he (fun j => congrFun ht j) i
  gap := fun _ h => (h trivial).elim

theorem small_k (N k : ℕ) (hk : k+1 ≤ 2048)
    {w : ℤ} {K : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) :
    ∃ b : ℕ, (b:ℝ) ≤ 12288 * scale w K * (N^k:ℕ) / ((k+1:ℕ):ℝ) ∧
      ∀ T : (Fin (k+1) → Fin N) → ℤ,
        Reads (fun x s => x s) w K b T := by
  exact budget_from_addresses hw hK (Nat.succ_pos k) (Nat.mul_le_mul_right (N^k) hk)
    (fun _ => ordinary N k (bits w K)) (fun _ => ⟨0,trivial⟩)

#print axioms radix_step
#print axioms radix_lt
#print axioms radix_injective
#print axioms separating_site
#print axioms small_k
end Twelve
