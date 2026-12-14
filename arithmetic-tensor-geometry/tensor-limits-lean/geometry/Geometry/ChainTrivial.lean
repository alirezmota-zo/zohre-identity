import Geometry.ChainSplit
import Geometry.ChainPeel

/-! # Initial dyadic estimates for the squaring chain -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {q g H : ℕ}

private lemma flat_tag (z : Tag q) (hz : wt z = 0) (i : Fin q) : z i = false := by
  have hj : bval (z i) ≤ wt z :=
    single_le_sum (f:=fun l => bval (z l)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  cases he : z i <;> simp [he,hz,bval] at *

private lemma diff_flat (F : Tag q → ℤ) (z : Tag q) (hz : ∀ i, z i = false) :
    diff z F = F z := by
  induction q with
  | zero => rw [diff,show z = Fin.elim0 by ext i; exact Fin.elim0 i]
  | succ q ih =>
    rw [diff,hz 0,if_neg (by decide : ¬ false = true)]
    rw [ih _ _ (fun i => hz i.succ)]
    congr 1
    ext i
    cases i using Fin.cases <;> simp [hz]

lemma tower_empty (g H : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) (s : ℕ)
    (z : Tag q) (hz : wt z = 0) : Peel g H (grade U z) 0 (diff z (tower g H U v s)) 1 := by
  have hf := flat_tag z hz
  have ht : tower g H U v s z = 1 := by
    induction s with
    | zero => simp [tower,injectE,hf]
    | succ s ih => simp [tower,injectE,hf,ih]
  exact ⟨0,by simp [diff_flat _ _ hf,ht,grade,hf]⟩

private lemma tower_start (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) (z : Tag q) :
    ∃ a, Peel g H (grade U z) 0 (diff z (tower g H U v 0)) a := by
  by_cases hz : wt z = 0
  · exact ⟨1,tower_empty g H U v 0 z hz⟩
  rw [show tower g H U v 0 = fun x => 1 + injectE g H U v 0 x by ext; rw [tower],
      diff_add,diff_one,if_neg hz,zero_add]
  by_cases hs : wt z = 1
  · exact ⟨_,injectE_single U v 0 (by simp) z hs⟩
  · rw [injectE_other g H U v 0 z hs]
    exact ⟨_,Peel.zero⟩

private lemma tower_advance (U : Fin q → ℕ) (hU : ∀ i, 1 ≤ U i) (v : ℕ → Fin q → ℤ)
    (s : ℕ) (hg : H*(s+1) ≤ g)
    (ih : ∀ y : Tag q, ∃ a, Peel g H (grade U y) (s*wt y) (diff y (tower g H U v s)) a)
    (z : Tag q) :
    Peel g H (grade U z) (s*wt z+1) (diff z (tower g H U v (s+1)))
      ((cTree 0 z : ℤ)*mult (v (s+1)) z) := by
  have hsq : Peel g H (grade U z) (s*wt z+1)
      (diff z (fun x => tower g H U v s x * tower g H U v s x)) 0 := by
    rw [diff_product]
    suffices ∀ p ∈ splits z, Peel g H (grade U z) (s*wt z+1)
        (diff p.1 (tower g H U v s) * diff p.2 (tower g H U v s)) 0 by
      simpa only [sum_const_zero] using Peel.sum (splits z) (a:=fun _ => 0) this
    intro p hp
    obtain ⟨a,ha⟩ := ih p.1
    obtain ⟨b,hb⟩ := ih p.2
    apply (ha.mul hb).discard
    rw [←Nat.mul_add s]
    by_cases hc : clean p
    · obtain ⟨hw,ht,_⟩ := split_clean U (v 0) hp hc
      rw [hw,ht,Nat.mul_succ H (s*wt z)]
      omega
    · obtain ⟨d,_,hw,ht⟩ := split_dirty U hU hp hc
      have hd : H*s*d ≤ g*d := Nat.mul_le_mul_right _ (by rw [Nat.mul_succ] at hg; omega)
      have ht' := Nat.mul_le_mul_left g ht
      rw [Nat.mul_add] at ht'
      rw [hw,Nat.mul_add s,Nat.mul_add H,←Nat.mul_assoc H s d,Nat.mul_succ H (s*wt z)]
      omega
  have he : Peel g H (grade U z) (s*wt z+1) (diff z (injectE g H U v (s+1)))
      ((cTree 0 z : ℤ)*mult (v (s+1)) z) := by
    by_cases hz : wt z = 1
    · simp only [cTree,hz,if_true,mul_one,Nat.cast_one,one_mul]
      exact injectE_single U v (s+1) (fun i => hg.trans (by simpa using Nat.mul_le_mul_left g (hU i))) z hz
    · rw [injectE_other _ _ _ _ _ z hz]
      simp only [cTree,if_neg hz,Nat.cast_zero,zero_mul]
      exact Peel.zero
  rw [show tower g H U v (s+1) =
    fun x => tower g H U v s x * tower g H U v s x + injectE g H U v (s+1) x by
      ext; rw [tower],diff_add]
  simpa only [zero_add] using hsq.add he

lemma tower_trivial (U : Fin q → ℕ) (hU : ∀ i, 1 ≤ U i) (v : ℕ → Fin q → ℤ)
    (s : ℕ) (hg : H*s+H ≤ g) (z : Tag q) :
    ∃ a, Peel g H (grade U z) (s*wt z) (diff z (tower g H U v s)) a := by
  induction s generalizing z with
  | zero => simpa only [zero_mul] using tower_start (g:=g) (H:=H) U v z
  | succ s ih =>
    have hg' : H*(s+1) ≤ g := by omega
    have ha := tower_advance U hU v s hg' (ih (by rw [←Nat.mul_succ]; exact hg')) z
    by_cases hz : wt z = 0
    · rw [hz,mul_zero]
      exact ⟨1,tower_empty g H U v _ z hz⟩
    by_cases hs : wt z = 1
    · rw [Nat.succ_mul,show s*wt z + wt z = s*wt z + 1 by rw [hs]]
      exact ⟨_,ha⟩
    · refine ⟨0,ha.discard ?_⟩
      rw [Nat.succ_mul,Nat.mul_succ H (s*wt z),Nat.mul_add H]
      have h2 := Nat.mul_le_mul_left H (show 2 ≤ wt z by omega)
      omega

lemma tower_base (U : Fin q → ℕ) (hU : ∀ i, 1 ≤ U i) (v : ℕ → Fin q → ℤ)
    (u : ℕ) (hu : 1 ≤ u) (hg : H*u+H ≤ g) (z : Tag q) :
    Peel g H (grade U z) ((u-1)*wt z+1) (diff z (tower g H U v u))
      ((cTree 0 z : ℤ)*mult (v u) z) := by
  cases u with
  | zero => omega
  | succ u =>
    have hg' : H*(u+1) ≤ g := by omega
    exact tower_advance U hU v u hg'
      (tower_trivial U hU v u (by rw [←Nat.mul_succ]; exact hg')) z

end TensorLimits.WalshDecode
