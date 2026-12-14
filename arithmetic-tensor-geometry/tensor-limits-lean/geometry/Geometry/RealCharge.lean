import Geometry.Exact
import Geometry.JointScale

/-! Corollary 9.4 for a real sum of logarithmic charges.
The class includes all integral parity readings, as well as the exact
coupled regime by Products.exact_subset. -/
noncomputable section
namespace TensorLimits.Products
open TensorLimits.Signatures TensorLimits.Depth TensorLimits.Entropy
open TensorLimits.Prediction Finset
open scoped Classical
variable {M k N : ℕ} {U : ℝ}

def chargeLog (r : Fin M → ℕ) := ∑ j, lg (2+r j)

def parityClass (k N : ℕ) (U : ℝ) : Set (Address k N → Bool) :=
  {f | ∃ (M : ℕ) (r : Fin M → ℕ) (u : Tables M k N), chargeLog r ≤ U ∧
    (∀ j a, Local ((2:ℚ)^r j * raw u j a)) ∧
    ∀ a, Parity (∑ j, raw u j a) (if f a then 1 else 0)}

def rounded (U : ℝ) := if U < 1 then 0 else ⌈U⌉₊

theorem rounded_le (hu : 0 ≤ U) : (rounded U:ℝ) ≤ 2*U := by
  unfold rounded
  split
  · simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu
  · linarith [Nat.ceil_lt_add_one hu]

lemma log_eq (r : Fin M → ℕ) :
    lg (∏ j, (2+(r j:ℝ))) = chargeLog r := by
  unfold chargeLog lg
  rw [Real.log_prod (by intro i _;positivity),Finset.sum_div]

lemma round_charge {r : Fin M → ℕ} (hr : chargeLog r ≤ U) : Charge (rounded U) r := by
  by_cases ht : U < 1
  · have hm : (M:ℝ) ≤ chargeLog r := by
      simpa using (sum_le_sum (s:=univ) (f:=fun _ : Fin M => (1:ℝ)) (g:=fun j => lg (2+r j))
        (fun j _ => lg_two.symm.le.trans
          (lg_mono (by norm_num) (le_add_of_nonneg_right (by positivity)))))
    have he : M < 1 := by exact_mod_cast (hm.trans_lt (hr.trans_lt ht))
    have : M = 0 := by omega
    subst M
    simp [Charge,rounded,ht]
  rw [rounded,if_neg ht]
  have hp := (log_eq r).le.trans (hr.trans (Nat.le_ceil U))
  rw [← lg_dyadic] at hp
  unfold lg at hp
  have h := (Real.log_le_log_iff
    (by positivity : (0:ℝ) < ∏ j, (2+(r j:ℝ))) (by positivity : (0:ℝ)<2^⌈U⌉₊)).mp
    ((div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))).mp hp)
  unfold Charge
  exact_mod_cast h

theorem parity_subset : parityClass k N U ⊆ labels k N (rounded U) := by
  rintro f ⟨M,r,u,hr,hu,hf⟩
  exact ⟨M,r,u,round_charge hr,hu,hf⟩

theorem corollary_9_4_real (hk : 0 < k) (hn : 0 < N) (hu : 0 ≤ U) :
    lg (parityClass k N U).ncard ≤ 28*k*N*U := by
  have h : (parityClass k N U).ncard ≤ 2^(14*k*N*rounded U) :=
    (Set.ncard_le_ncard parity_subset).trans (cancellation_bound hk hn _)
  by_cases hz : (parityClass k N U).ncard = 0
  · simp only [hz,Nat.cast_zero,lg,Real.log_zero,zero_div]
    positivity
  apply le_trans (lg_mono (by positivity) (show ((parityClass k N U).ncard:ℝ) ≤
    2^(14*k*N*rounded U) by exact_mod_cast h))
  rw [lg_dyadic]
  push_cast
  exact (mul_le_mul_of_nonneg_left (rounded_le hu)
    (by positivity : (0:ℝ) ≤ 14*k*N)).trans (by exact le_of_eq (by ring))

theorem real_hard_label (hk : 0 < k) (hn : 0 < N) (hu : 0 ≤ U) {s : ℕ}
    (h : 28*(k:ℝ)*N*U < s) (pos : Fin s → Address k N) :
    ∃ a : Fin s → Bool, ∀ f ∈ parityClass k N U, ¬ ∀ i, f (pos i) = a i := by
  by_contra! hs
  have h₁ := shattering hk hn (rounded U) s pos (by
    intro a
    obtain ⟨f,hf,he⟩ := hs a
    exact ⟨f,parity_subset hf,he⟩)
  have h₂ : (s:ℝ) ≤ 14*k*N*rounded U := by exact_mod_cast h₁
  have h₃ := mul_le_mul_of_nonneg_left (rounded_le hu) (by positivity : (0:ℝ) ≤ 14*k*N)
  linarith
end TensorLimits.Products
