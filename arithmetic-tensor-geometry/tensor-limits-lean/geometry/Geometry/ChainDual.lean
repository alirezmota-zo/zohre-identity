import Geometry.ChainTrivial

/-! # The linear score bound and its equality terms -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {q g H : ℕ}

def dualLead (v : ℕ → Fin q → ℤ) (u : ℕ) : ℕ → Tag q → ℤ
  | 0, z => (cTree 0 z : ℤ) * mult (v u) z
  | f+1, z =>
    (∑ p ∈ (splits z).filter clean, dualLead v u f p.1 * dualLead v u f p.2) +
    (if f = 0 ∧ wt z = 1 then mult (v (u+1)) z else 0)

lemma dual_special (v : ℕ → Fin q → ℤ) (u : ℕ) (hv : v (u+1) = v u)
    (f : ℕ) (z : Tag q) :
    dualLead v u f z = (cTree f z : ℤ) * mult (v u) z := by
  induction f generalizing z with
  | zero => rfl
  | succ f ih =>
    rw [dualLead,cTree,hv,Nat.cast_add,Nat.cast_sum,add_mul,Finset.sum_mul,add_comm]
    congr 1
    · split <;> simp
    · refine sum_congr rfl (fun p hp => ?_)
      obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
      rw [ih,ih,Nat.cast_mul,←(split_clean (fun _ => 1) (v u) hp₁ hp₂).2.2]
      ring

lemma dual_square (U : Fin q → ℕ) (hU : ∀ i, 1 ≤ U i) (F L : Tag q → ℤ)
    (m k : ℕ) (hg : H*m + H ≤ g)
    (h : ∀ z, Peel g H (grade U z) (m*wt z+k) (diff z F) (L z)) (z : Tag q) :
    Peel g H (grade U z) (m*wt z+k*2) (diff z (fun x => F x * F x))
      (∑ p ∈ (splits z).filter clean, L p.1 * L p.2) := by
  rw [diff_product,sum_filter]
  apply Peel.sum
  intro p hp
  have hh := (h p.1).mul (h p.2)
  rw [show m*wt p.1+k+(m*wt p.2+k) = m*(wt p.1+wt p.2)+k*2 by ring] at hh
  by_cases hc : clean p
  · obtain ⟨hw,hu,_⟩ := split_clean U (fun _ => 1) hp hc
    rw [if_pos hc]
    rwa [hw,hu] at hh
  · rw [if_neg hc]
    obtain ⟨d,hd,hw,hu⟩ := split_dirty U hU hp hc
    rw [hw] at hh
    apply hh.discard
    have h₁ := Nat.mul_le_mul_left g hu
    have h₂ := Nat.mul_le_mul_right d hg
    have h₃ := Nat.le_mul_of_pos_right H hd
    rw [Nat.mul_add] at h₁
    rw [Nat.add_mul] at h₂
    rw [Nat.mul_add m, Nat.mul_add H, Nat.mul_add H, ← Nat.mul_assoc H m d,Nat.mul_add H]
    omega

lemma dual_inject (U : Fin q → ℕ) (hU : ∀ i, 1 ≤ U i) (v : ℕ → Fin q → ℤ)
    (u f : ℕ) (hu : 1 ≤ u) (hg : H*(u+(f+1)) ≤ g) (z : Tag q) :
    Peel g H (grade U z) ((u-1)*wt z+2^(f+1)) (diff z (injectE g H U v (u+(f+1))))
      (if f=0 ∧ wt z = 1 then mult (v (u+1)) z else 0) := by
  by_cases hz : wt z = 1
  · have hi := injectE_single U v (u+(f+1))
      (fun i => hg.trans (Nat.le_mul_of_pos_right g (hU i))) z hz
    rw [hz,mul_one]
    cases f with
    | zero =>
      rw [show u-1+2^(0+1) = u+(0+1) by omega, if_pos ⟨rfl,rfl⟩]
      exact hi
    | succ f =>
      rw [if_neg (by simp)]
      apply hi.discard
      rw [Nat.add_assoc, ←Nat.mul_succ]
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      have hh : f+4 ≤ 2^(f+1+1) := by
        clear hi hg
        induction f with
        | zero => decide
        | succ f ih =>
          exact le_trans (show f+1+4 ≤ (f+4)*2 by omega) ((Nat.mul_le_mul_right 2 ih).trans (pow_succ 2 (f+1+1)).ge)
      omega
  · rw [injectE_other _ _ _ _ _ _ hz,if_neg (fun h => hz h.2)]
    exact Peel.zero

lemma tower_dual (U : Fin q → ℕ) (hU : ∀ i, 1 ≤ U i) (v : ℕ → Fin q → ℤ)
    (u f : ℕ) (hu : 1 ≤ u) (hg : H*(u+f)+H ≤ g) (z : Tag q) :
    Peel g H (grade U z) ((u-1)*wt z+2^f) (diff z (tower g H U v (u+f)))
      (dualLead v u f z) := by
  induction f generalizing z with
  | zero => exact tower_base U hU v u hu hg z
  | succ f ih =>
    have hb := Nat.mul_le_mul_left H (show u+f ≤ u+(f+1) by omega)
    have hm := Nat.mul_le_mul_left H (show u-1 ≤ u+(f+1) by omega)
    have hs := dual_square U hU (tower g H U v (u+f)) (dualLead v u f)
      (u-1) (2^f) (by omega : H*(u-1)+H ≤ g) (fun y => ih (by omega) y) z
    rw [←pow_succ] at hs
    have hi := dual_inject U hU v u f hu (by omega : H*(u+(f+1)) ≤ g) z
    rw [dualLead,←Nat.add_assoc u f 1,show tower g H U v (u+f+1) =
      fun x => tower g H U v (u+f) x * tower g H U v (u+f) x + injectE g H U v (u+f+1) x by
        ext; rw [tower],diff_add]
    exact hs.add hi

end TensorLimits.WalshDecode
