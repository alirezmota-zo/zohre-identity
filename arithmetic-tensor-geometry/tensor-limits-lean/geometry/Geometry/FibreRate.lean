import Geometry.BooleanUpper

/-! # Comparing the loss across dyadic fibres with the input length -/
namespace TensorLimits.BooleanPrediction

lemma fibre_rate (n : ℕ) (hn : 128 ≤ n.log2) :
    (16*4^(n.log2/8)*(n.log2+1) + 4097)*(n.log2+1) ≤ n := by
  let k := n.log2 / 8
  have h : k+1 ≤ 2^k := Nat.lt_pow_self (by decide)
  have hk : n.log2+1 ≤ 8 * 2^k := by unfold k at *; omega
  have hc : 4097 ≤ (2:ℕ)^(3*k) := by
    apply le_trans (show 4097 ≤ 2^13 by decide)
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have he : (4:ℕ)^k = 2^(2*k) := by rw [pow_mul]; rfl
  have hl : 16*4^k*(n.log2+1) ≤ 128*2^(3*k) := by
    apply le_trans (Nat.mul_le_mul_left _ hk)
    rw [he,show 3*k=2*k+k by omega,pow_add]
    exact le_of_eq (by ring)
  calc
    _ ≤ (129*2^(3*k))*(8*2^k) := Nat.mul_le_mul (by change 16*4^k*(n.log2+1)+4097 ≤ _;omega) hk
    _ = (129*8)*2^(4*k) := by rw [show 4*k=3*k+k by omega,pow_add]; ring
    _ ≤ 2^11*2^(4*k) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(11+4*k) := (pow_add _ _ _).symm
    _ ≤ 2^n.log2 := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    _ ≤ n := Nat.log2_self_le (fun h => by subst n; norm_num at hn)

lemma fibre_range (n d : ℕ) (hn : 128 ≤ n.log2) (hd : d ≤ n.log2) :
    n ≤ 2*(n-d) ∧ 0 < n-d ∧ n.log2/8 ≤ 2^(n-d) := by
  have h := fibre_rate n hn
  rw [Nat.add_mul] at h
  have hh : n-d < (2:ℕ)^(n-d) := Nat.lt_pow_self (by decide)
  omega

end TensorLimits.BooleanPrediction
