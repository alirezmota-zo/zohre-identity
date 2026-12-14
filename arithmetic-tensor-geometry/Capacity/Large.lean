import Capacity.Gap

/-!
# The opposite integrality gap for a large modulus

The same mixed partial at a bounded point is too small to be a nonzero
multiple of the power of two contributed by the modulus. The budget
dichotomy chooses which estimate applies.
-/

namespace Capacity

/-- A large modulus dominates all mixed partials of sufficiently low order. -/
theorem reverse_small {m d s b q : ℕ} (c : Finset (Fin m) → ℤ) (I : Finset (Fin m))
    (x : Fin m → ℝ) (hm : m = 4*d) (hc : ∀ A, A.card ≠ d → c A = 0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (hi : 16*I.card ≤ 3*m) (hx : ∀ i, |x i| ≤ 2)
    (hq : 64 ≤ q) (hbud : 32*(1+(b:ℝ)/q)*s < m) :
    |(2:ℝ)^(b*s)*jet (fun A => (c A : ℝ)) I x| < (2:ℝ)^(q*(d-I.card-s)) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh : 32*(q+b)*s < q*m := by
    field_simp at hbud
    exact_mod_cast hbud
  have h1 := Nat.mul_le_mul_left q hi
  have h2 := Nat.mul_le_mul_right m hq
  have h3 := Nat.mul_le_mul_left q (show d ≤ d-I.card-s + (I.card+s) by omega)
  have h4 := congrArg (fun z => q*z) hm
  have h5 : 0 ≤ q*s := Nat.zero_le _
  have hs : b*s+(m+(d-I.card)) < q*(d-I.card-s) := by
    dsimp only at h4
    linarith only [h1, h2, h3, h4, h5, hm, hh, Nat.sub_le d I.card, Nat.zero_le m]
  have hjet := jet_bound c I x (2:ℝ)⁻¹ hc hn (by simpa using hx) (by norm_num)
  rw [inv_inv] at hjet
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(b*s))]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hjet (by positivity))
  rw [← pow_add, ← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) hs

/-- Twice the base-two accuracy exponent meets the budget threshold. -/
theorem log_lower {K : ℝ} (hK : 2^8 ≤ K) : 16 ≤ 2*(Real.log K / Real.log 2) := by
  have h8 := Real.log_le_log (by norm_num) hK
  rw [Real.log_pow] at h8
  norm_num at h8
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith only [h8]

/-- The larger of the modulus exponent and twice the accuracy exponent
suffices, even when they are unrelated. -/
theorem budget_cases {m q M r b : ℕ} {t : ℝ} (ht : 16 ≤ t)
    (hb : 64*(r:ℝ)*(M*(1+(b:ℝ)/max (q:ℝ) t)) < m) :
    (32*(1+(b:ℝ)/q)*(↑(M*(r-1) : ℕ) : ℝ) < m ∧ 64 ≤ q) ∨
    16*(1+(b:ℝ)/t)*(↑(M*(r-1) : ℕ) : ℝ) < m := by
  have ht' : 0 < t := by linarith
  have hsub : (↑(M*(r-1) : ℕ) : ℝ) ≤ (r:ℝ)*M := by
    exact_mod_cast (show M*(r-1) ≤ r*M by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (Nat.sub_le _ _))
  by_cases h : (q:ℝ) ≤ t
  · right
    rw [max_eq_right h] at hb
    apply lt_of_le_of_lt _ hb
    calc
      _ ≤ 16*(1+(b:ℝ)/t)*(r*M) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ (r:ℝ)*M*(1+(b:ℝ)/t) by positivity]
  · have hq := lt_of_not_ge h
    have hq' : 0 < (q:ℝ) := lt_trans ht' hq
    rw [max_eq_left hq.le] at hb
    by_cases h64 : 64 ≤ q
    · left
      refine ⟨lt_of_le_of_lt ?_ hb, h64⟩
      calc
        _ ≤ 32*(1+(b:ℝ)/q)*(r*M) := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ ≤ _ := by linarith only [show 0 ≤ (r:ℝ)*M*(1+(b:ℝ)/q) by positivity]
    · right
      have hq4 : (q:ℝ) ≤ 4*t := by
        have hh : (q:ℝ) < 64 := by exact_mod_cast Nat.lt_of_not_ge h64
        linarith
      have hr : 16*(1+(b:ℝ)/t) ≤ 64*(1+(b:ℝ)/q) := by
        field_simp
        linarith only [mul_le_mul_of_nonneg_left hq4 (Nat.cast_nonneg (α := ℝ) b),
          show 0 ≤ (q:ℝ)*t by positivity]
      apply lt_of_le_of_lt _ hb
      calc
        _ ≤ (64*(1+(b:ℝ)/q))*(r*M) := mul_le_mul hr hsub (by positivity) (by positivity)
        _ = _ := by ring

end Capacity
