import Geometry.WalshTheorem

/-! # Uniform spacing and cost bounds for the shared chain

The extra scale in the tag rows fits inside one additional copy of the
original spacing. The two extra logarithms in the grid bound come from
the number of heights and the separation of different tag weights.
-/
namespace TensorLimits.WalshDecode

def chainDepth (n q : ℕ) := depthCost n q + (2*q+1)*(2*q)
def chainLength (q : ℕ) := 2*(256*(q+9))+q+2
def chainP (n q : ℕ) (w K : ℤ) := chainDepth n q + n + overhead w K + 1
def chainG (n q : ℕ) (w K : ℤ) := (chainDepth n q+1)*chainLength q + chainP n q w K

private lemma chain_spacing_bound (n q : ℕ) (hn : 200 ≤ n) (w K : ℤ) :
    chainP n q w K ≤ 2 * spacing n q w K := by
  have he : (2*q+1)*(2*q)+1 ≤ 7168*n*(q+9)^3 := by
    apply le_trans _ (Nat.mul_le_mul_right _ (show 8 ≤ 7168*n by omega))
    have hq : (2*q+1)*(2*q) ≤ (2*(q+9))*(2*(q+9)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h₂ := Nat.pow_le_pow_right (show 0 < q+9 by omega) (show 2 ≤ 3 by decide)
    have h₁ : 0 < (q+9)^3 := by positivity
    linarith only [hq, h₂, h₁]
  unfold chainP chainDepth spacing depthCost
  omega

private lemma chain_stride_bound (n q : ℕ) (hn : 200 ≤ n) (w K : ℤ) :
    chainG n q w K ≤ 2048 * spacing n q w K * (q+9) := by
  calc
    _ ≤ chainP n q w K * (chainLength q + 1) := by
      rw [chainG, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by unfold chainP; omega)) le_rfl
    _ ≤ 2 * spacing n q w K * (1024 * (q+9)) :=
      Nat.mul_le_mul (chain_spacing_bound n q hn w K) (by unfold chainLength; omega)
    _ = _ := by ring

theorem chain_bounds (n a q : ℕ) (hn : 200 ≤ n) (ha : a+q=n)
    (hm : 100*2^q ≤ n) (hm' : n < 200*2^q) (w K : ℤ) (hw : 0 < w) (hk : 0 < K) :
    w*K*2^(chainDepth n q+n) ≤ 2^chainP n q w K ∧
    chainG n q w K*((q+1)*2^(a+1)) ≤ (2048*constantFactor w K)*2^n*(firstLog n)^5 ∧
    q+8+2*chainLength q+1 ≤ 1100*firstLog n := by
  have hq : q ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  refine ⟨?_, ?_, by unfold chainLength firstLog; omega⟩
  · have h : w*K ≤ (2:ℤ)^(overhead w K) := by
      apply le_trans (Int.le_natAbs : w*K ≤ ((w*K).natAbs:ℤ))
      unfold overhead
      exact_mod_cast ((Nat.lt_log2_self (n:=(w*K).natAbs)).le)
    have hp := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ 2^(chainDepth n q+n) by positivity)
    rw [← pow_add, add_comm (overhead w K)] at hp
    rw [chainP, pow_succ]
    have hs : (0:ℤ) < w*K*2^(chainDepth n q+n) := by positivity
    linarith only [hp,hs]
  · have hb : spacing n q w K * 2^(a+1) ≤ constantFactor w K * 2^n * (q+9)^3 :=
      grid_size (by omega) ha hm' w K
    calc
      _ ≤ 2048 * spacing n q w K * (q+9) * ((q+9)*2^(a+1)) :=
        Nat.mul_le_mul (chain_stride_bound n q hn w K)
          (Nat.mul_le_mul_right _ (by omega))
      _ = 2048 * (spacing n q w K * 2^(a+1)) * (q+9)^2 := by ring
      _ ≤ 2048 * (constantFactor w K * 2^n * (q+9)^3) * (q+9)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
      _ = (2048*constantFactor w K)*2^n*(q+9)^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold firstLog; omega) 5)

end TensorLimits.WalshDecode
