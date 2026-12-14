import Std

/-! Integer packing lengths for Theorem 7.1. The block size uses
one more than the binary logarithm of the radix, including for exact
powers of two. -/
namespace TensorLimits.MaskLengths

def blocks (w d : Nat) := max 1 ((d-2)/(w.log2+1))
def digits (w d : Nat) := min w.log2 (d-2)
def modulus (w b d : Nat) := if d ≤ w.log2 then 2^b*w else 2^b*w^blocks w d

theorem pos {w : Nat} (hw : 2 ≤ w) (b d : Nat) : 0 < modulus w b d := by
  have hw' : 0 < w := by omega
  unfold modulus
  split
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) hw'
  · exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hw')

theorem ternary {w : Nat} (hw : 2 ≤ w) (hd : 8 ≤ w.log2) :
    3^(w.log2/2) ≤ w ∧ w.log2 ≤ 6*(w.log2/2) ∧ w ≤ 2^(w.log2+1) := by
  refine ⟨?_, by omega, Nat.le_of_lt Nat.lt_log2_self⟩
  calc
    _ ≤ (2^2)^(w.log2/2) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(w.log2/2)) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^w.log2 := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ w := Nat.log2_self_le (by omega)

private theorem floor_lower {t d : Nat} (ht : 1 ≤ t) (hd : 8 ≤ d) :
    d ≤ 6*(min t (d-2) * max 1 ((d-2)/(t+1))) := by
  let a := max 1 ((d-2)/(t+1))
  have ha : 1 ≤ a := Nat.le_max_left _ _
  by_cases hc : t ≤ d-2
  · rw [Nat.min_eq_left hc]
    have hdiv : (d-2)/(t+1) < a+1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    have hb : d-2 < (a+1)*(t+1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp hdiv
    have hstep : (a+1)*(t+1) ≤ (2*a)*(2*t) :=
      Nat.mul_le_mul (by omega) (by omega)
    have he : (2*a)*(2*t) = 4*(t*a) := by
      rw [Nat.mul_mul_mul_comm, Nat.mul_comm a t]
    have hf := Nat.mul_le_mul ht ha
    rw [he] at hstep
    change d ≤ 6*(t*a)
    omega
  · rw [Nat.min_eq_right (by omega)]
    have hs := Nat.mul_le_mul_left (d-2) ha
    rw [Nat.mul_one] at hs
    change d ≤ 6*((d-2)*a)
    omega

private theorem floor_upper {t d : Nat} (h : t < d) :
    (t+1)*(max 1 ((d-2)/(t+1))-1) + min t (d-2) ≤ d-2 ∧
    (t+1)*max 1 ((d-2)/(t+1)) ≤ d := by
  by_cases hc : (d-2)/(t+1) ≤ 1
  · rw [Nat.max_eq_left hc]
    simp only [Nat.sub_self, Nat.mul_zero, Nat.mul_one, Nat.zero_add]
    omega
  · rw [Nat.max_eq_right (by omega)]
    have hdiv := Nat.mul_div_le (d-2) (t+1)
    have he := Nat.mul_sub_left_distrib (t+1) ((d-2)/(t+1)) 1
    rw [Nat.mul_one] at he
    have hh := Nat.mul_le_mul_left (t+1) (show 1 ≤ (d-2)/(t+1) by omega)
    rw [Nat.mul_one] at hh
    omega

theorem binary {w d : Nat} (hw : 2 ≤ w) (hd : 8 ≤ d) (h : w.log2 < d) :
    2^digits w d ≤ w ∧ 4*(w^(blocks w d-1)*2^digits w d) ≤ 2^d ∧
    d ≤ 6*(digits w d * blocks w d) ∧ w^blocks w d ≤ 2^(d+1) := by
  have ht : 1 ≤ w.log2 := (Nat.le_log2 (by omega)).mpr hw
  have hpow (a : Nat) : w^a ≤ 2^((w.log2+1)*a) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _
  obtain ⟨hu,hv⟩ := floor_upper h
  refine ⟨(Nat.le_log2 (by omega)).mp (Nat.min_le_left _ _),?_,floor_lower ht hd,?_⟩
  · calc
      _ ≤ 2^2 * (2^((w.log2+1)*(blocks w d-1)) * 2^digits w d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hpow _))
      _ ≤ 2^d := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold blocks digits
        omega
  · exact Nat.le_trans (hpow _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ_of_le hv))

theorem packed {n q w d b s : Nat} (hd : 1 ≤ d) (hq : d ≤ 6*q)
    (hw : w ≤ 2^(d+1)) (h : n^q ≤ (2^b*w)^s) : n^d ≤ 2^(12*(b+d)*s) := by
  by_cases hn : n = 0
  · rw [hn,Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  calc
    _ ≤ n^(q*6) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (n^q)^6 := Nat.pow_mul _ _ _
    _ ≤ ((2^b*2^(d+1))^s)^6 := Nat.pow_le_pow_left
      (Nat.le_trans h (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) _)) _
    _ ≤ 2^(12*(b+d)*s) := by
      rw [← Nat.pow_add, ← Nat.pow_mul 2 _ s, ← Nat.pow_mul 2 _ 6, Nat.mul_right_comm (b+(d+1)) s 6]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

end TensorLimits.MaskLengths
