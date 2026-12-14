import Geometry.BooleanUpper

/-! # Dyadic budgets for prediction

The first regime spends a block of logarithmically many features per
address. The second spends one majority bit per address. The last uses
the exact table. All estimates use the common prediction scale.
-/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Entropy
open TensorLimits.Prediction (lg_two lg_mono lg_dyadic)

private lemma round_budget (u v : ℝ) (k : ℕ) (h : u ≤ 2^k*v) :
    ∃ d ≤ k, u ≤ 2^d*v ∧ (d=0 ∨ 2^d*v ≤ 2*u) := by
  induction k with
  | zero => exact ⟨0,le_rfl,h,Or.inl rfl⟩
  | succ k ih =>
    by_cases h' : u ≤ 2^k*v
    · obtain ⟨d,hd,he,hf⟩ := ih h'
      exact ⟨d,by omega,he,hf⟩
    · exact ⟨k+1,le_rfl,h,Or.inr (by rw [pow_succ]; linarith)⟩

private lemma size_at_height {n d : ℕ} {m : ℝ} (hn : 2 ≤ n) (hm : 0 < m)
    (hd : n.log2 ≤ d) (hd' : m ≤ 2^d) : m ≤ scale n m * (2*(d+1:ℝ)) := by
  have hl : 1 ≤ lg (n+m) := lg_two.symm.le.trans
    (lg_mono (by norm_num) ((show (2:ℝ) ≤ n by exact_mod_cast hn).trans
      (le_add_of_nonneg_right hm.le)))
  have hb : (n:ℝ) ≤ 2^(d+1) := by
    exact_mod_cast ((Nat.lt_log2_self (n:=n)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd)))
  have hg : lg (n+m) ≤ 2*(d+1:ℝ) := by
    have hp : (n:ℝ)+m ≤ 2^(d+2) := by rw [pow_succ,pow_succ]; rw [pow_succ] at hb; linarith
    apply (lg_mono (by positivity) hp).trans
    rw [lg_dyadic]
    push_cast
    linarith
  have hs : 1 ≤ scale n m := le_max_left _ _
  have hu : m / lg (n+m) ≤ scale n m := le_max_right _ _
  exact ((div_le_iff₀ (by linarith : 0 < lg (n+m))).mp hu).trans
    (mul_le_mul_of_nonneg_left hg (by linarith))

private lemma cost_at_height {n d : ℕ} {m : ℝ} (hn : 2 ≤ n) (hm : 0 < m)
    (hd : n.log2 ≤ d) (hd' : m ≤ 2^d) (h : 2^d ≤ 32768*m) :
    (32:ℝ)*2^d ≤ 10000000*scale n m*(d+1) := by
  linarith only [h,size_at_height hn hm hd hd',hm]

theorem fibre_scale (n : ℕ) (hn : 128 ≤ n.log2) (m : ℝ) (hm : 0 < m) (hm' : m ≤ 2^n) :
    ((∃ d ≤ n.log2, 4096*m ≤ 2^d*((n.log2/8:ℕ):ℝ) ∧ (8:ℝ)*2^d ≤ 10000000*scale n m) ∨
     (∃ d ≤ n, n.log2 ≤ d ∧ 16384*m ≤ (2:ℝ)^d ∧ (32:ℝ)*2^d ≤ 10000000*scale n m*(d+1)) ∨
     (32:ℝ)*2^n ≤ 10000000*scale n m*(n+1)) := by
  have hn' : 2 ≤ n := by
    by_contra! h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl <;> contradiction
  let l := n.log2
  let k := l/8
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by unfold k l;omega)
  have hp : 0 < (2:ℝ)^l := by positivity
  have hs : 1 ≤ scale n m := le_max_left _ _
  by_cases h : 4096*m ≤ 2^l*(k:ℝ)
  · obtain ⟨d,hd,h₁,h₂⟩ := round_budget _ _ l h
    refine Or.inl ⟨d,hd,h₁,?_⟩
    rcases h₂ with rfl|h₂
    · rw [pow_zero]; linarith only [hs]
    have hk' : (k:ℝ) ≤ 2^l := by
      exact_mod_cast (show k ≤ 2^l from (Nat.div_le_self _ _).trans Nat.lt_two_pow_self.le)
    have hml : m ≤ 2^(l+l) := by
      rw [pow_add]
      linarith only [h,hm,mul_le_mul_of_nonneg_left hk' hp.le]
    have hl : (l:ℝ) + l + 1 ≤ 32 * k := by
      exact_mod_cast (show l+l+1 ≤ 32*k by unfold k l; omega)
    have hc := size_at_height hn' hm (show n.log2 ≤ l+l by unfold l;omega) hml
    push_cast at hc
    apply (mul_le_mul_iff_left₀ (by linarith : 0 < (k:ℝ))).mp
    linarith only [h₂,hc,hm,mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ scale n m)]
  right
  by_cases h' : 16384*m ≤ (2:ℝ)^n
  · obtain ⟨d,hd,h₁,h₂⟩ := round_budget (16384*m) 1 n (by simpa)
    rw [mul_one] at h₁
    have hld : l ≤ d := by
      by_contra! hh
      have hpow : (2:ℝ)^d ≤ 2^l := pow_le_pow_right₀ (by norm_num) hh.le
      linarith only [h,h₁,hm,hpow,mul_le_mul_of_nonneg_left hk hp.le]
    have hd0 : d ≠ 0 := by unfold l at hld;omega
    have := h₂.resolve_left hd0
    exact Or.inl ⟨d,hd,hld,h₁,cost_at_height hn' hm hld (by linarith) (by linarith)⟩
  · have hl : n.log2 ≤ n :=
      (Nat.lt_two_pow_self (n:=n.log2)).le.trans (Nat.log2_self_le (by omega))
    exact Or.inr (cost_at_height hn' hm hl hm' (by linarith))

end TensorLimits.BooleanPrediction
