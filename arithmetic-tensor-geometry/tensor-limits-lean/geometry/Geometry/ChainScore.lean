import Geometry.ChainBase
import Mathlib.Data.Nat.Log

/-! # Scores for all heights of a shared chain

At levels too small to use the maximizing cut, use the cut at height one.
This keeps successive scores close even where a tag has too many leaves.
-/

namespace TensorLimits.WalshDecode

def cScore (s l : ℕ) : ℕ :=
  if s = 0 ∨ l = 0 then 0 else
    let f := min (Nat.clog 2 l) (s-1)
    (s-f-1)*l + 2^f

lemma cScore_zero (s : ℕ) : cScore s 0 = 0 := by simp [cScore]

lemma cScore_base (l : ℕ) : cScore 0 l = 0 := by simp [cScore]

lemma cScore_dual (s l : ℕ) (hs : 1 ≤ s) (hl : 1 ≤ l) :
    ∃ u f, 1 ≤ u ∧ s = u+f ∧ cScore s l = (u-1)*l+2^f := by
  let f := min (Nat.clog 2 l) (s-1)
  have hf : f ≤ s-1 := min_le_right _ _
  refine ⟨s-f,f,by omega,by omega,?_⟩
  rw [cScore,if_neg (by omega)]

lemma cScore_full (u l : ℕ) (hu : 1 ≤ u) (hl : 1 ≤ l) :
    cScore (u + Nat.clog 2 l) l = (u-1)*l+2^Nat.clog 2 l := by
  simp only [cScore,if_neg (by omega : ¬(u+Nat.clog 2 l = 0 ∨ l = 0)),
    min_eq_left (by omega : Nat.clog 2 l ≤ u + Nat.clog 2 l - 1),Nat.add_sub_cancel]

lemma cLog_limits (l : ℕ) (hl : 1 ≤ l) :
    2^Nat.clog 2 l ≤ 2*l ∧ l ≤ 2^Nat.clog 2 l ∧ Nat.clog 2 l ≤ l := by
  refine ⟨?_,Nat.le_pow_clog (by decide) _,Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le⟩
  cases h : Nat.clog 2 l with
  | zero => simp; omega
  | succ f =>
    have hk : 2^f < l := Nat.pow_lt_of_lt_clog (by omega)
    rw [Nat.pow_succ]
    omega

private lemma cLog_inc (s l : ℕ) (hl : 1 ≤ l) :
    let f := min (Nat.clog 2 l) (s-1)
    let g := min (Nat.clog 2 (l+1)) (s-1)
    g = f ∨ (g = f+1 ∧ 2^f = l) := by
  dsimp
  have hlo := Nat.clog_mono_right 2 (show l ≤ l+1 by omega)
  have hhi : Nat.clog 2 (l+1) ≤ Nat.clog 2 l + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) l
    omega
  by_cases h : Nat.clog 2 l < Nat.clog 2 (l+1)
  · by_cases h' : Nat.clog 2 l < s-1
    · right
      refine ⟨by omega,?_⟩
      rw [min_eq_left h'.le]
      exact (Nat.clog_lt_clog_succ_iff (by decide : 1 < 2)).mp h
    · left; omega
  · left; omega

lemma cScore_step (s l : ℕ) : cScore s (l+1) ≤ cScore s l + s := by
  by_cases hs : s = 0
  · simp [hs,cScore_base]
  by_cases hl : l = 0
  · subst l
    simp [cScore,Nat.clog_one_right,hs]
    omega
  let f := min (Nat.clog 2 l) (s-1)
  let g := min (Nat.clog 2 (l+1)) (s-1)
  have hg : g ≤ s-1 := min_le_right _ _
  simp only [cScore,if_neg (by omega : ¬(s = 0 ∨ l+1 = 0)),if_neg (by omega : ¬(s = 0 ∨ l = 0))]
  change (s-g-1)*(l+1) + 2^g ≤ (s-f-1)*l + 2^f + s
  rw [Nat.mul_succ]
  rcases cLog_inc s l (by omega) with he | ⟨he,hp⟩
  · rw [show g=f from he]
    omega
  · have hfg : g = f+1 := he
    have hd : s-f-1 = s-g-1+1 := by omega
    rw [hd,Nat.succ_mul,show 2^g = 2^f * 2 by rw [hfg,Nat.pow_succ]]
    have : 2^f = l := hp
    omega

lemma cScore_le (s l : ℕ) : cScore s l ≤ s*l := by
  induction l with
  | zero => simp [cScore_zero]
  | succ l ih =>
    rw [Nat.mul_succ]
    exact (cScore_step s l).trans (Nat.add_le_add_right ih _)

lemma chain_step (s q t : ℕ) : cScore s ((t+1) % (q+1)) ≤ cScore s (t % (q+1)) + s := by
  have hm := Nat.mod_lt t (show 0 < q+1 by omega)
  rw [← Nat.mod_add_mod t (q+1) 1]
  by_cases h : t % (q+1) < q
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact cScore_step _ _
  · rw [show t % (q+1) + 1 = q+1 by omega,Nat.mod_self,cScore_zero]
    omega

end TensorLimits.WalshDecode
