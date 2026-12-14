import Discovery.Breakpoint

/-!
# A residue filter with dyadic coefficients

For a large modulus p take c = 2^q ⌊p/2^q⌋ / p.  The rational c is close
to one, and c*p is divisible by 2^q.  Rounding c down to a dyadic grid
costs one further half of the error budget, uniformly for all bounded U.
-/

namespace Discovery.Upper
open ArithmeticBlock

private theorem scale_error {p h q : ℕ} (hp : 2^(h+q+1) ≤ p) :
    ∃ (c : ℚ) (t : ℕ), (p:ℚ)*c = (2:ℚ)^q * t ∧
      0 ≤ 1-c ∧ 1-c ≤ ((2:ℚ)^(h+1))⁻¹ := by
  let t := p / 2^q
  let c := (2:ℚ)^q * t / p
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hpc : (p:ℚ)*c = (2:ℚ)^q * t := by
    unfold c
    rw [mul_div_cancel₀ _ (by positivity : (p:ℚ) ≠ 0)]
  refine ⟨c, t, hpc, ?_, ?_⟩
  · apply sub_nonneg.mpr
    apply (div_le_one (by positivity : (0:ℚ)<p)).mpr
    exact_mod_cast Nat.mul_div_le p (2^q)
  · have he : (p:ℚ) * (1-c) = ((p % 2^q : ℕ) : ℚ) := by
      have h : ((p % 2^q : ℕ) : ℚ) + 2^q * (t:ℚ) = p := by
        unfold t
        exact_mod_cast Nat.mod_add_div p (2^q)
      rw [mul_sub, mul_one, hpc]
      exact sub_eq_of_eq_add h.symm
    have hle : (2:ℚ)^(h+1) * ((p % 2^q : ℕ) : ℚ) ≤ p := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (show ((p % 2^q : ℕ) : ℚ) ≤ (2:ℚ)^q by
          exact_mod_cast (Nat.mod_lt p (by positivity : 0 < 2^q)).le) (by positivity))
      rw [← pow_add, show h+1+q = h+q+1 by omega]
      exact_mod_cast hp
    rw [← one_div, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<p)
    rw [← mul_assoc, he, mul_comm, mul_one]
    exact hle

private theorem dyadic_floor (c : ℚ) (b : ℕ) :
    ∃ v : ℚ, OnGrid b v ∧ 0 ≤ c-v ∧ c-v ≤ ((2:ℚ)^b)⁻¹ := by
  let t := ⌊(2:ℚ)^b * c⌋
  let v := (t : ℚ) / (2:ℚ)^b
  have h : (2:ℚ)^b * v = t := by
    unfold v
    rw [mul_div_cancel₀ _ (by positivity : (2:ℚ)^b ≠ 0)]
  refine ⟨v, ⟨t,h⟩, ?_, ?_⟩
  · apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<2^b)
    rw [h]
    exact Int.floor_le _
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<2^b)
    rw [mul_sub,h,mul_inv_cancel₀ (by positivity)]
    have hlt : (2:ℚ)^b * c < t + 1 := Int.lt_floor_add_one _
    linarith only [hlt]

/-- One common last-site coefficient for every bounded input with residue
zero or one. No primality assumption on p is needed for this step. -/
theorem round_entry {p h q w : ℕ} (hp : 2^(h+q+1) ≤ p) :
    ∃ v : ℚ, ∀ (U a : ℕ), U ≤ 2^w → a ≤ 1 → U ≡ a [MOD p] →
      ∃ G E : ℚ, (a:ℚ) = (U:ℚ)*v + G + E ∧ OnGrid (h+1+w) ((U:ℚ)*v) ∧
        Divisible q G ∧ |E| ≤ ((2:ℚ)^h)⁻¹ := by
  obtain ⟨c,t,hpc,hc₀,hc⟩ := scale_error hp
  obtain ⟨v,⟨z,hz⟩,hv₀,hv⟩ := dyadic_floor c (h+1+w)
  refine ⟨v, ?_⟩
  intro U a hU ha hm
  have hap : a < p := lt_of_le_of_lt ha (lt_of_lt_of_le
    (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : h+q+1 ≠ 0)) hp)
  have hmod : U % p = a := (show U % p = a % p from hm).trans (Nat.mod_eq_of_lt hap)
  let m := U / p
  have he : (a:ℚ) + (p:ℚ)*m = U := by
    have ht := Nat.mod_add_div U p
    rw [hmod] at ht
    unfold m
    exact_mod_cast ht
  let j : ℤ := -(↑t * ↑m)
  refine ⟨(2:ℚ)^q * (j:ℚ), (a:ℚ)*(1-c)+(U:ℚ)*(c-v), ?_, ?_, ⟨j,rfl⟩, ?_⟩
  · unfold j
    push_cast
    linear_combination c * he - (m:ℚ) * hpc
  · refine ⟨U*z, ?_⟩
    rw [mul_left_comm, hz, Int.cast_mul, Int.cast_natCast]
  · have ha' : (a:ℚ)*(1-c) ≤ ((2:ℚ)^(h+1))⁻¹ := by
      exact le_trans (mul_le_of_le_one_left hc₀ (by exact_mod_cast ha)) hc
    have hU' : (U:ℚ)*(c-v) ≤ ((2:ℚ)^(h+1))⁻¹ := by
      apply le_trans (mul_le_mul (by exact_mod_cast hU : (U:ℚ) ≤ 2^w) hv hv₀ (by positivity))
      rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hc₀)
      (mul_nonneg (Nat.cast_nonneg _) hv₀))]
    apply le_trans (add_le_add ha' hU')
    rw [pow_succ, mul_inv_rev]
    linarith

end Discovery.Upper
