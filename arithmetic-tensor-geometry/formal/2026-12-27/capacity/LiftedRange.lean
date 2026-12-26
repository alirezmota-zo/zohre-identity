import BinaryRange

/-! Combining the binary range and the high-digit checksum. -/
namespace Twelve.Concrete

variable {Q u v A : ℕ} [NeZero A]

def packed (h : Coeff (v+1) (ZMod A)) (x : Labels Q u v) :=
  binary h x + span₂ u A * checksum (digits x)

def span₁ (Q u v A : ℕ) := span₂ u A * (2 * Q^(u+v))

theorem packed_lt (hv : v+1 ≤ 2^u) (h : Coeff (v+1) (ZMod A)) (x : Labels Q u v) :
    packed h x < span₁ Q u v A := by
  have hl := binary_lt hv h x
  have hu := Nat.mul_le_mul_left (span₂ u A) (checksum_lt (digits x))
  rw [Nat.mul_succ] at hu
  unfold packed span₁
  omega

theorem unpack_binary (hv : v+1 ≤ 2^u) (h : Coeff (v+1) (ZMod A)) (x : Labels Q u v) :
    packed h x % span₂ u A = binary h x := by
  unfold packed
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (binary_lt hv h x)]

theorem unpack_digits (hv : v+1 ≤ 2^u) (h : Coeff (v+1) (ZMod A)) (x : Labels Q u v) :
    packed h x / span₂ u A = checksum (digits x) := by
  unfold packed
  rw [Nat.add_mul_div_left _ _ (span₂_pos u A), Nat.div_eq_of_lt (binary_lt hv h x), zero_add]

theorem packed_hash (hv : v+1 ≤ 2^u) (h : Coeff (v+1) (ZMod A)) (x : Labels Q u v) :
    hashWord h (tail x) = ((packed h x % span₂ u A : ℕ) : ZMod A) := by
  rw [unpack_binary hv, binary_cast]

theorem packed_separate (hv : v+1 ≤ 2^u) (h : Coeff (v+1) (ZMod A))
    {x y : Labels Q u v} (e : packed h x = packed h y)
    (i : Fin (u+v+1)) (hi : x i = y i) : digits x = digits y := by
  apply checksum_recover _ _ _ i (congrArg high hi)
  rw [← unpack_digits hv h x, e, unpack_digits hv h y]

theorem packed_inj (hv : v+1 ≤ 2^u) (h : Coeff (v+1) (ZMod A))
    {x y : Labels Q u v} (e : packed h x = packed h y)
    (ed : digits x = digits y) (et : tail x = tail y) : x = y := by
  apply binary_inj h _ _ _ ed et
  rw [← unpack_binary hv h x, e, unpack_binary hv h y]

#print axioms packed_lt
#print axioms unpack_binary
#print axioms unpack_digits
#print axioms packed_hash
#print axioms packed_separate
#print axioms packed_inj
end Twelve.Concrete
