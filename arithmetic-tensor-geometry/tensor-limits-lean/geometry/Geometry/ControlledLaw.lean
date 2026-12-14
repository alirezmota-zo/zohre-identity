import Geometry.ControlledSlots
import Mathlib.Analysis.SpecificLimits.Normed

/-! The controlled family. All asymptotic quantifiers range over the
same executable sequence. The comparison with the external fixed-base
rank estimate is used only in showing that the successful prefixes grow. -/
namespace TensorLimits.Controlled
open TensorLimits.Blocks TensorLimits.Persistence TensorLimits.Extremal
open Filter
variable {n j : ℕ} {a : ℝ}

theorem subexp {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (n:ℝ) ≤ ((2:ℝ)^n)^c := by
  have hr : 1 < (2:ℝ)^c := Real.one_lt_rpow (by norm_num) hc
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨m,fun n hn => ?_⟩
  have h := (div_lt_iff₀ (by positivity : 0 < ((2:ℝ)^c)^n)).mp (hm n hn)
  simpa [Real.rpow_pow_comm (by norm_num : 0 ≤ (2:ℝ))] using h.le

theorem cap_bound (n : ℕ) (hj : 0 < j) :
    (cap n j:ℝ) ≤ ((2:ℝ)^n)^(1/(j:ℝ)) := by
  apply le_of_pow_le_pow_left₀ hj.ne' (by positivity)
  rw [one_div,Real.rpow_inv_natCast_pow (by positivity) hj.ne']
  exact_mod_cast (show (cap n j)^j ≤ 2^n by
    rw [cap,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))

theorem finite_real (h : 0 < stage n) :
    (rank (family n):ℝ) ≤
      (n:ℝ)*(((2:ℝ)^n)^(beta+1/(stage n:ℝ))*((cap n (stage n):ℝ)*(cap n (stage n):ℝ))) := by
  have hv : 0 < v (stage n) := by unfold v; positivity
  apply le_of_pow_le_pow_left₀ hv.ne' (by positivity)
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),← exponent_eq h,
    div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  exact_mod_cast finite_bound n h

theorem finite_slack {c : ℝ} (h : 0 < stage n)
    (hn : (n:ℝ) ≤ ((2:ℝ)^n)^c) :
    (rank (family n):ℝ) ≤ ((2:ℝ)^n)^(beta + c + 3/(stage n:ℝ)) := by
  let x := (2:ℝ)^n
  let d := 1/(stage n:ℝ)
  have hc : (cap n (stage n):ℝ) ≤ x^d := cap_bound n h
  have hx : 0 < x := by unfold x; positivity
  refine (finite_real h).trans ?_
  calc
    _ ≤ x^c * (x^(beta+d) * (x^d * x^d)) :=
      mul_le_mul hn (mul_le_mul_of_nonneg_left (mul_le_mul hc hc (by positivity)
        (by positivity)) (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
      change x^_ = x^_
      congr 1
      unfold d
      ring

theorem rank_law (upper : UniversalUpper) (ha : beta < a) :
    ∃ n₀, ∀ n ≥ n₀, (rank (family n):ℝ) ≤ ((2:ℝ)^n)^a := by
  obtain ⟨c,hc,hc'⟩ := exists_between (sub_pos.mpr ha)
  obtain ⟨m,hm⟩ := subexp hc
  have hp : 0 < a-beta-c := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (3/(a-beta-c))
  have hj' : 0 < j := by exact_mod_cast (lt_trans (by positivity) hj : (0:ℝ) < j)
  obtain ⟨t,ht⟩ := stage_large upper hj'
  refine ⟨m+t,?_⟩
  intro n hn
  have hs := ht n (by omega)
  have h := hj'.trans_le hs
  refine (finite_slack h (hm n (by omega))).trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ?_)
  have he : 3/(stage n:ℝ) < a-beta-c := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hp).mp (hj.trans_le (Nat.cast_le.mpr hs))
  linarith

theorem lower_general (upper : UniversalUpper) {mode : Mode} (test : FiniteTest mode)
    {p r g : ℕ} (hp : Below p r) (hg : 0 < g) :
    ∃ n₀, ∀ n ≥ n₀, ∀ w t b M : ℕ, 2 ≤ w → 2 ∣ w → 0 < t → n ≤ g*t →
      Reading mode (family n) w t b M → Budget p r n t b M :=
  persistence test (delayed_of_full (full_slots upper)) hp hg

theorem theorem_2_4 (upper : UniversalUpper) {mode : Mode} (test : FiniteTest mode)
    {p r : ℕ} (hp : Below p r) (ha : beta < a) :
    ∃ n₀, ∀ n ≥ n₀, Binary (family n) ∧
      (rank (family n):ℝ) ≤ ((2:ℝ)^n)^a ∧
      ∀ q : ℕ, 0 < q →
        Coupled mode (family n) q 0 (rank (family n)) ∧
        ∀ b M, Coupled mode (family n) q b M →
          2^(p*n)*(q+3*n)^r ≤ (M*(q+3*n+b))^r := by
  have hd := delayed_of_full (full_slots upper)
  obtain ⟨m,hm⟩ := delayed_nonzero hd
  obtain ⟨t,ht⟩ := rank_law upper ha
  obtain ⟨k,hk⟩ := coupled_persistence test hd hp
  refine ⟨m+t+k,?_⟩
  intro n hn
  refine ⟨binary n,ht n (by omega),?_⟩
  intro q hq
  exact ⟨exact_coupled mode (binary_exact_rank _ (binary n) (hm n (by omega)) q),
    fun b M => hk n (by omega) q b M hq⟩

end TensorLimits.Controlled
