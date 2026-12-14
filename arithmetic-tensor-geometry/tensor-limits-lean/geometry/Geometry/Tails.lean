import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite prediction classes

The exact exponential moment counts all binary targets. A tail estimate
and a finite union bound give deterministic existence, with explicit
constants, for the prediction arguments in Sections 8–11.
-/
namespace TensorLimits.Tails
noncomputable section
open Real Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

def hits (p T : α → Bool) := (univ.filter fun i => T i = p i).card

def score (p T : α → Bool) : ℝ :=
  ∑ i, if T i = p i then (1:ℝ) else -1

omit [DecidableEq α] in
theorem score_eq (p T : α → Bool) :
    score p T = 2 * (hits p T : ℝ) - Fintype.card α := by
  unfold score hits
  rw [← Finset.sum_boole]
  rw [Finset.mul_sum]
  have h : (Fintype.card α : ℝ) = ∑ _ : α, (1:ℝ) := by simp
  rw [h, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> norm_num

theorem exponential_moment (p : α → Bool) (t : ℝ) :
    ∑ T : α → Bool, exp (t * score p T) =
    (exp t + exp (-t)) ^ Fintype.card α := by
  simp only [score,Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : α => Bool)
    (fun i a => exp (t * (if a = p i then 1 else -1)))]
  have he (i : α) : (∑ a : Bool, exp (t * (if a = p i then 1 else -1))) = exp t + exp (-t) := by
    rw [Fintype.sum_bool]
    cases p i <;> simp; ring
  simp only [he, prod_const, card_univ]

def ball (p : α → Bool) (η : ℝ) : Finset (α → Bool) :=
  univ.filter fun T => (1/2+η) * Fintype.card α ≤ (hits p T : ℝ)

theorem mem_ball {p T : α → Bool} {η : ℝ} :
    T ∈ ball p η ↔ (1/2+η) * Fintype.card α ≤ (hits p T : ℝ) := by
  simp [ball]

theorem chernoff (p : α → Bool) (η t : ℝ) (ht : 0 ≤ t) :
    ((ball p η).card : ℝ) * exp (t * (2*η*Fintype.card α)) ≤
      (exp t + exp (-t))^Fintype.card α := by
  rw [← exponential_moment p t,← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (s := ball p η) (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le))
  apply sum_le_sum
  intro T hT
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ht
  rw [score_eq]
  linarith [mem_ball.mp hT]


theorem two_point {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    exp t + exp (-t) ≤ 2 * exp (t^2/2) := by
  have h₁ := (abs_le.mp (Real.exp_bound (n:=4) (x:=t)
    (by rwa [abs_of_nonneg ht]) (by decide))).2
  have h₂ := (abs_le.mp (Real.exp_bound (n:=4) (x:=-t)
    (by rwa [abs_neg, abs_of_nonneg ht]) (by decide))).2
  norm_num [abs_neg, abs_of_nonneg ht, Finset.sum_range_succ, Nat.factorial] at h₁ h₂
  have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ t^2/4+1 by positivity)
    (Real.add_one_le_exp (t^2/4)) 2
  rw [←Real.exp_nat_mul, show (↑(2:ℕ):ℝ)*(t^2/4) = t^2/2 by push_cast; ring] at hs
  linarith [sq_nonneg (t^2)]

/-- One-sided Hoeffding bound for complete binary words, in counting form. -/
theorem hamming_tail (p : α → Bool) {η : ℝ} (hη : 0 ≤ η) (hhalf : η ≤ 1/2) :
    ((ball p η).card:ℝ) ≤ 2^Fintype.card α * exp (-2*η^2*Fintype.card α) := by
  have hm := chernoff p η (2*η) (by positivity)
  have h := hm.trans (pow_le_pow_left₀ (by positivity)
    (two_point (by positivity : 0 ≤ 2*η) (by linarith)) _)
  rw [mul_pow, ←Real.exp_nat_mul] at h
  apply le_of_mul_le_mul_right _ (exp_pos (2*η*(2*η*Fintype.card α)))
  rw [mul_assoc _ (exp _), ←exp_add]
  refine le_trans h (le_of_eq ?_)
  congr 2
  ring

def covered (C : Finset (α → Bool)) (η : ℝ) :=
  C.biUnion fun p => ball p η

theorem mem_covered {C : Finset (α → Bool)} {T : α → Bool} {η : ℝ} :
    T ∈ covered C η ↔ ∃ p ∈ C, (1/2+η) * Fintype.card α ≤ (hits p T : ℝ) := by
  simp [covered,mem_ball]

theorem union_tail (C : Finset (α → Bool)) {η : ℝ} (hη : 0 ≤ η) (hhalf : η ≤ 1/2) :
    ((covered C η).card:ℝ) ≤ 2^Fintype.card α * (C.card * exp (-2*η^2*Fintype.card α)) := by
  calc
    _ ≤ ∑ p ∈ C, ((ball p η).card:ℝ) := by
      unfold covered
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ C, 2^Fintype.card α * exp (-2*η^2*Fintype.card α) :=
      Finset.sum_le_sum (fun p _ => hamming_tail p hη hhalf)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- A class described by L bits pays an additional R bits in the exponent
to bring the exceptional fraction down to 2^(-R). In Section 10 take
L = C W and R = 3 W. -/
theorem record_bound (C : Finset (α → Bool)) {L R : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (hcodes : C.card ≤ 2^L)
    (hbudget : (L:ℝ) + R ≤ 2 * η^2 * Fintype.card α) :
    ((covered C η).card:ℝ) * 2^R ≤ 2^Fintype.card α := by
  have hsize : (C.card:ℝ) * 2^R ≤ exp (2 * η^2 * Fintype.card α) := by
    calc
      _ ≤ (2:ℝ)^L * 2^R := mul_le_mul_of_nonneg_right (by exact_mod_cast hcodes) (by positivity)
      _ = 2^(L+R) := (pow_add _ _ _).symm
      _ ≤ exp 1 ^ (L+R) := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ ≤ _ := by
        rw [←Real.exp_nat_mul, Nat.cast_add, mul_one]
        exact Real.exp_le_exp.mpr hbudget
  have hc := mul_le_mul_of_nonneg_right (union_tail C hη hhalf)
    (show (0:ℝ) ≤ 2^R by positivity)
  refine le_trans hc ?_
  rw [neg_mul,neg_mul,exp_neg]
  calc
    _ = 2^Fintype.card α * ((C.card:ℝ) * 2^R / exp (2*η^2*Fintype.card α)) := by
      rw [div_eq_mul_inv]; ring
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left ((div_le_one (exp_pos _)).mpr hsize)
        (show (0:ℝ) ≤ 2^Fintype.card α by positivity)

theorem exists_hard (C : Finset (α → Bool)) {η : ℝ} (hη : 0 ≤ η) (hhalf : η ≤ 1/2)
    (hsmall : (C.card:ℝ) < exp (2*η^2*Fintype.card α)) :
    ∃ T : α → Bool, ∀ p ∈ C, (hits p T : ℝ) < (1/2+η) * Fintype.card α := by
  have hs : (C.card:ℝ)*exp (-2*η^2*Fintype.card α) < 1 := by
    rw [neg_mul,neg_mul,exp_neg, ←div_eq_mul_inv]
    exact (div_lt_one (exp_pos _)).mpr hsmall
  have hc : ((covered C η).card:ℝ) < 2^Fintype.card α :=
    lt_of_le_of_lt (union_tail C hη hhalf) (by simpa using mul_lt_mul_of_pos_left hs (show (0:ℝ) < 2^Fintype.card α by positivity))
  by_contra! hn
  have he : covered C η = univ := by
    ext T
    simp only [mem_covered, mem_univ, iff_true]
    exact hn T
  rw [he, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hc
  simp at hc

end
end TensorLimits.Tails
