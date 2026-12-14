import Geometry.LocalRows
import Geometry.Hadamard
import Geometry.JointScale

/-! The simultaneous selection bound with rank certified by a largest
nonsingular minor. A separate question is the space complexity of local
membership queries. -/
noncomputable section
namespace TensorLimits.LocalSelection
open TensorLimits.Prediction TensorLimits.Entropy
open Finset Matrix
open scoped Classical
variable {ι J : Type} [Fintype ι] [Fintype J] {r : ℕ}

lemma log_budget (r s : ℕ) {B : ℝ} (hB : 1 ≤ B) (h : (2:ℝ)^s ≤ 2^r * B^r) :
    (s:ℝ) ≤ r*(1 + lg B) := by
  have hb : 0 < B := by linarith
  have ht := lg_mono (by positivity) h
  rw [lg_dyadic] at ht
  apply ht.trans
  unfold lg
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    add_div,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  exact le_of_eq (by ring)

theorem lemma_8_3_selection (A : Matrix ι J ℤ) (ρ : Fin r ↪ ι) (hr : full A ρ)
    (f₀ : Fin r → J) (h₀ : (mat (A.submatrix ρ id) f₀).det ≠ 0)
    (B : ℝ) (hb : 1 ≤ B) (h : ∀ j, ∑ i, (A i j : ℝ)^2 ≤ B^2) :
    ∃ S : Finset J, (S.card:ℝ) ≤ r * (1 + lg B) ∧
      ∀ p : ℕ, 2 ≤ p → ∃ f ∈ bases S r,
        (mat (A.submatrix ρ id) f).det ≠ 0 ∧ SpansAt A f p := by
  obtain ⟨S,hs,hall⟩ := all_rows A ρ hr f₀ h₀
  refine ⟨S,log_budget _ _ hb ?_,hall⟩
  have hsize : (2:ℝ)^S.card ≤ 2^r * (minor (A.submatrix ρ id) f₀:ℝ) := by
    exact_mod_cast hs
  apply hsize.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hadamard _ (by linarith)
  intro j
  change ∑ i, (A (ρ i) (f₀ j) : ℝ)^2 ≤ B^2
  apply le_trans _ (h (f₀ j))
  rw [← sum_image (f:=fun i => (A i (f₀ j) : ℝ)^2) (g:=ρ) ρ.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)

end TensorLimits.LocalSelection
