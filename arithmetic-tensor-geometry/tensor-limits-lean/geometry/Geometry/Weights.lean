import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The anisotropic monomial count used in Lemma 9.2.
We use a finite box and a product of geometric sums with ratio exp(-1/(8K)). -/
namespace TensorLimits.Weights
noncomputable section
open Real Finset
open scoped Classical
variable {I : Type} [Fintype I] {K : I → ℝ}

def wt (K : I → ℝ) (e : I → ℕ) : ℝ := ∑ i, (e i : ℝ) / K i

def allowed (K : I → ℝ) (e : I → ℕ) (v : ℕ) := wt K e ≤ v

lemma empty (K : I → ℝ) : allowed K (fun _ => 0) 0 := by simp [allowed, wt]

lemma add {e f : I → ℕ} {v u : ℕ} (he : allowed K e v) (hf : allowed K f u) :
    allowed K (fun i => e i + f i) (v+u) := by
  simpa only [allowed,wt,Nat.cast_add,add_div,sum_add_distrib] using
    (show wt K e + wt K f ≤ (v:ℝ) + u from add_le_add he hf)

lemma step {e : I → ℕ} {v : ℕ} (he : allowed K e v) : allowed K e (v+1) :=
  he.trans (by simp)

private lemma geom_exp {k : ℝ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ j ∈ range n, Real.exp (-(1/(8*k))) ^ j ≤ 9*k := by
  have hk0 : 0 < k := by linarith
  let t := 1/(8*k)
  have ht : 0 < t := by unfold t; positivity
  have hm : (1 + t)*exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul, add_comm]
    exact Real.add_one_le_exp t
  have hi : (8*k)*t = 1 := by unfold t; field_simp
  have he : 1 ≤ (9*k)*(1-exp (-t)) := by
    have hlt := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    calc
      1 ≤ (8*k+1)*(1-exp (-t)) := by
        have hmi : 8*k * ((1+t)*exp (-t)) ≤ 8*k := by nlinarith
        rw [← mul_assoc,mul_add,mul_one,hi] at hmi
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)))
  rw [geom_sum_mul_neg]
  exact (sub_le_self _ (by positivity)).trans he

def box (K : I → ℝ) (v : ℕ) (i : I) := range (⌊(v:ℝ)*K i⌋₊+1)

def exps (K : I → ℝ) (v : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset (box K v)).filter (fun e => allowed K e v)

lemma mem_exps (hk : ∀ i, 1 ≤ K i) {e : I → ℕ} {v : ℕ} :
    e ∈ exps K v ↔ allowed K e v := by
  rw [exps, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  simp only [box, mem_range, Nat.lt_succ_iff]
  have hi : 0 < K i := lt_of_lt_of_le zero_lt_one (hk i)
  apply Nat.le_floor
  apply (div_le_iff₀ hi).mp
  exact (single_le_sum (f := fun j => (e j : ℝ) / K j)
    (fun j _ => div_nonneg (by positivity) (zero_le_one.trans (hk j))) (mem_univ i)).trans h

theorem weighted_count (hk : ∀ i, 1 ≤ K i) (v : ℕ) :
    ((exps K v).card : ℝ) * Real.exp (-(v:ℝ)/8) ≤ ∏ i, 9*K i := by
  let f := fun (i : I) (j : ℕ) => Real.exp (-(1/(8*K i))) ^ j
  have hp (e : I → ℕ) : ∏ i, f i (e i) = Real.exp (-wt K e/8) := by
    dsimp only [f]
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum,wt, ← Finset.sum_neg_distrib, Finset.sum_div]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  calc
    _ = ∑ _e ∈ exps K v, Real.exp (-(v:ℝ)/8) := by simp
    _ ≤ ∑ e ∈ exps K v, ∏ i, f i (e i) := by
      apply sum_le_sum
      intro e he
      rw [hp,Real.exp_le_exp]
      have h : wt K e ≤ (v:ℝ) := (mem_exps hk).mp he
      linarith
    _ ≤ ∑ e ∈ Fintype.piFinset (box K v), ∏ i, f i (e i) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro e _ _
      rw [hp]
      exact (Real.exp_pos _).le
    _ = ∏ i, ∑ j ∈ box K v i, f i j := (prod_univ_sum (box K v) f).symm
    _ ≤ _ := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ =>
      (pow_pos (Real.exp_pos _) _).le)) (fun i _ => geom_exp (hk i) _)

/-- Applying the count at one more than the floor of log₂ H.
The counting hypothesis is exactly the conclusion of the signature argument. -/
theorem compression (hk : ∀ i, 1 ≤ K i) {H : ℕ} (hh : 1 ≤ H)
    (hc : H ≤ (exps K (H.log2 + 1)).card) :
    Real.log H ≤ 2 * ∑ i, Real.log (12*K i) := by
  have hne : H ≠ 0 := by omega
  have hp : 0 < (H:ℝ) := by positivity
  have h9 i : 0 < 9*K i := by linarith [hk i]
  have h12 i : 1 ≤ 12*K i := by linarith [hk i]
  by_cases he : H = 1
  · rw [he,Nat.cast_one,Real.log_one]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => Real.log_nonneg (h12 i))
  have hl : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith
  have hlo : (2:ℝ)^H.log2 ≤ H := by exact_mod_cast Nat.log2_self_le hne
  have hll := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow] at hll
  have h2 : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num)
    (by exact_mod_cast (by omega : 2 ≤ H))
  have hv : ((H.log2 + 1 : ℕ):ℝ) ≤ 4 * Real.log H := by
    push_cast
    nlinarith [(show 0 ≤ (H.log2:ℝ) by positivity)]
  have hmem := weighted_count hk (H.log2 + 1)
  have ht := (mul_le_mul_of_nonneg_right (show (H:ℝ) ≤ _ from Nat.cast_le.mpr hc)
    (Real.exp_pos _).le).trans hmem
  have hr := Real.log_le_log (mul_pos hp (Real.exp_pos _)) ht
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_prod (fun i _ => (h9 i).ne'),
    Real.log_exp] at hr
  have hn : ∑ i, Real.log (9*K i) ≤ ∑ i, Real.log (12*K i) :=
    sum_le_sum fun i _ => Real.log_le_log (h9 i) (by linarith [hk i])
  linarith

end
end TensorLimits.Weights
