import Std

/-! A polynomial bit bound for the joint description in Lemma 7.2.
The two factors count zero patterns and digit patterns within a zero pattern. -/
namespace TensorLimits.RatioBits

def width (r s a p : Nat) : Nat :=
  (3*(r+s+1)^2 + 2*r + a + (p.log2+1)*(a+1) + 4)*(r*s)

private theorem mul_bits {x y u v : Nat} (hx : x ≤ 2^u) (hy : y ≤ 2^v) :
    x*y ≤ 2^(u+v) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hx hy

private theorem add_one {x u : Nat} (h : x ≤ 2^u) : x+1 ≤ 2^(u+1) := by
  rw [Nat.pow_succ]
  have : 0 < 2^u := Nat.pow_pos (by decide)
  omega

theorem card_le {r s a p m : Nat} (hm : m ≤ 2^((r+s+1)^2)) :
    (m*r + 1)^(r*s) * (m*m*((a+1)*(2*r*p^a)*p)+1)^(r*s) ≤ 2^width r s a p := by
  have hr : r ≤ 2^r := Nat.le_of_lt Nat.lt_two_pow_self
  have ha : a+1 ≤ 2^(a+1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hp : p ≤ 2^(p.log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have hpa : p^a ≤ 2^((p.log2+1)*a) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hp _
  have hd := mul_bits (mul_bits ha (mul_bits (mul_bits (show 2 ≤ 2^1 by decide) hr) hpa)) hp
  have h := mul_bits (add_one (mul_bits hm hr)) (add_one (mul_bits (mul_bits hm hm) hd))
  unfold width
  rw [← Nat.mul_pow, Nat.pow_mul 2 _ (r*s)]
  apply Nat.pow_le_pow_left
  refine Nat.le_trans h ?_
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_succ (p.log2+1)]
  omega

end TensorLimits.RatioBits
