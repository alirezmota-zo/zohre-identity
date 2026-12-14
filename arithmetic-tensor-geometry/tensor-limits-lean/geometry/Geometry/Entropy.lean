import Geometry.Binomial
import Geometry.Weights

/-! An explicit mixed-characteristic estimate for Lemma 6.2.
The missing-pattern length is chosen from the number of words. -/
namespace TensorLimits.Entropy
noncomputable section
open Real TensorLimits.Signatures

private lemma simplex_growth (a b : ℕ) {x : ℝ} (hx : 0 < x) :
    (simplexCard a b:ℝ) ≤ (1+x)^a * (1+x⁻¹)^b := by
  have hx' : 1 ≤ 1+x := le_add_of_nonneg_right hx.le
  have hi : 1 ≤ 1+x⁻¹ := le_add_of_nonneg_right (by positivity)
  induction a generalizing b with
  | zero => simpa [simplexCard] using (one_le_pow₀ hi : 1 ≤ (1+x⁻¹)^b)
  | succ a ih =>
    induction b with
    | zero => simpa [simplexCard] using (one_le_pow₀ hx' : 1 ≤ (1+x)^(a+1))
    | succ b ib =>
      rw [simplexCard, Nat.cast_add]
      apply le_trans (add_le_add (ih (b+1)) ib)
      rw [pow_succ (1+x),pow_succ (1+x⁻¹)]
      have h : (1+x⁻¹) + (1+x) = (1+x) * (1+x⁻¹) := by
        field_simp
        ring
      calc
        _ = (1+x)^a * (1+x⁻¹)^b * ((1+x⁻¹) + (1+x)) := by ring
        _ ≤ _ := by rw [h]; exact le_of_eq (by ring)


theorem simplex_exp (a d v : ℕ) (hd : 1 ≤ d) :
    (simplexCard a (d*v):ℝ) ≤ (1+8*(d:ℝ))^a * exp ((v:ℝ)/8) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  apply le_trans (simplex_growth a (d*v) (by positivity : (0:ℝ) < 8*d))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh : (1+(8*(d:ℝ))⁻¹) ≤ exp ((8*d)⁻¹) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  apply le_trans (pow_le_pow_left₀ (by positivity) hh (d*v))
  rw [← Real.exp_nat_mul, Nat.cast_mul,show (d:ℝ)*v*(8*(d:ℝ))⁻¹ = v/8 by field_simp]

theorem absorb {n : ℕ} (hn : 2 ≤ n) :
    exp (((n.log2+1:ℕ):ℝ)/8)^2 ≤ n := by
  have hlog : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    linarith
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h₂ : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have he := Real.log_le_log (show (0:ℝ) < 2^n.log2 by positivity)
    (show (2:ℝ)^n.log2 ≤ n by exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0))
  rw [Real.log_pow] at he
  apply (Real.log_le_log_iff (by positivity) hp).mp
  rw [Real.log_pow,Real.log_exp]
  push_cast
  nlinarith [show (0:ℝ) ≤ n.log2 by positivity]

def cost (m L : ℕ) := 2*(m+2)^2*(2+L.log2)


theorem subset_bits {n m L v R : ℕ} (hn : n ≤ 2^m) (hv : v ≤ m+1)
    (h : 2^n ≤ (2*(n*(2^(m*(m+1))*L^v))+1)^R) :
    n ≤ cost m L * R := by
  let t := m*(m+1)
  have hm : n*(2^t * L^v) ≤ 2^m * (2^t * (2^(L.log2+1))^(m+1)) :=
    Nat.mul_le_mul hn (Nat.mul_le_mul_left _ (le_trans
      (Nat.pow_le_pow_left (Nat.lt_log2_self (n:=L)).le v)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) hv)))
  rw [← pow_mul,← pow_add,← pow_add] at hm
  let e := m+(t+(L.log2+1)*(m+1))
  have h₁ : 2*(n*(2^t*L^v))+1 ≤ 2^(e+2) := by
    rw [pow_add]
    have hp := Nat.two_pow_pos e
    change n*(2^t * L^v) ≤ 2^e at hm
    omega
  have h₂ : e+2 ≤ cost m L := by
    unfold cost
    dsimp [e,t]
    nlinarith [Nat.zero_le (m^2*L.log2), Nat.zero_le (m*L.log2)]
  have ht := h.trans (Nat.pow_le_pow_left (h₁.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) h₂)) R)
  rw [← pow_mul] at ht
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht


theorem word_count {n m L d a : ℕ} (hn : n ≤ 2^m) (hd : 1 ≤ d)
    (h : 2^n ≤ (2*(n*(2^(m*(m+1))*L^(n.log2+1)))+1) ^ simplexCard a (d*(n.log2+1))) :
    n ≤ (cost m L * (1+8*d)^a)^2 := by
  by_cases hsmall : n < 2
  · exact (show n ≤ 1 by omega).trans (by unfold cost; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hv : n.log2+1 ≤ m+1 := by
    apply (Nat.log2_lt (by omega : n ≠ 0)).mpr
    rw [pow_succ]
    omega
  have hc := subset_bits hn hv h
  have hc' : (n:ℝ) ≤ (cost m L:ℝ) * simplexCard a (d*(n.log2+1)) := by exact_mod_cast hc
  let A : ℝ := (cost m L:ℝ) * (1+8*(d:ℝ))^a
  let E : ℝ := exp (((n.log2+1:ℕ):ℝ)/8)
  have hh : (n:ℝ) ≤ A * E := by
    dsimp [A,E]
    rw [mul_assoc]
    exact hc'.trans (mul_le_mul_of_nonneg_left (simplex_exp _ _ _ hd) (by positivity))
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : (n:ℝ)^2 ≤ A^2*n := by
    have h₂ := pow_le_pow_left₀ hp.le hh 2
    rw [mul_pow] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left (absorb (by omega : 2 ≤ n)) (sq_nonneg _))
  rw [sq (n:ℝ)] at hsq
  have hu := le_of_mul_le_mul_right hsq hp
  dsimp [A] at hu
  exact_mod_cast hu


def lg (x : ℝ) := Real.log x / Real.log 2

theorem log_words {n m L d a : ℕ} (hn : 0 < n) (hL : 1 ≤ L)
    (h : n ≤ (cost m L * (1+8*d)^a)^2) :
    lg n ≤ 6 * (a * lg (2+d) + lg (2+m) + lg (2+lg L)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from hL)
  have hh : (L.log2:ℝ) ≤ lg L := by
    have ht := Real.log_le_log (show (0:ℝ) < 2^L.log2 by positivity)
      (show (2:ℝ)^L.log2 ≤ L by exact_mod_cast Nat.log2_self_le (by omega : L ≠ 0))
    rw [Real.log_pow] at ht
    exact (le_div_iff₀ h₂).mpr ht
  have h0 : 0 ≤ lg L := (Nat.cast_nonneg _).trans hh
  have hc : (n:ℝ) ≤ (2*((m:ℝ)+2)^2*(2+L.log2)*(1+8*d)^a)^2 := by
    unfold cost at h
    exact_mod_cast h
  have hp := Real.log_le_log (Nat.cast_pos.mpr hn) hc
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_pow,add_comm (m:ℝ)] at hp
  have hd : Real.log (1+8*(d:ℝ)) ≤ 3 * Real.log (2+d) := by
    have e : 1+8*(d:ℝ) ≤ (2+d:ℝ)^3 := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) d, show 0 ≤ (d:ℝ)^3 by positivity]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) e
  have hm : Real.log 2 ≤ Real.log (2+m:ℝ) :=
    Real.log_le_log (by norm_num) (by simp)
  have hh' := Real.log_le_log (show (0:ℝ) < 2+L.log2 by positivity) (add_le_add_right hh 2)
  have hz := Real.log_nonneg (show 1 ≤ 2+lg L by linarith)
  change Real.log n / Real.log 2 ≤ 6 * ((a:ℝ) * (Real.log (2+d) / Real.log 2) +
    Real.log (2+m) / Real.log 2 + Real.log (2+lg L) / Real.log 2)
  rw [← mul_div_assoc,← add_div,← add_div,← mul_div_assoc,div_le_div_iff_of_pos_right h₂]
  push_cast at hp
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) a)]

end
end TensorLimits.Entropy
