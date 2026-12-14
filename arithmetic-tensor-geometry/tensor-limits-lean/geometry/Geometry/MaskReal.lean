import Geometry.ErrorMinorTensor
import Geometry.MaskClear
import Geometry.MaskGap
import Geometry.MaskSmall

/-! The large modulus case of Theorem 7.1. Work with the lift divided
by the modulus. Only the low-rank rows in its determinant need the
denominator 2^b w. -/
noncomputable section
namespace TensorLimits.ErrorMinor
open Matrix
open scoped Classical
variable {ι κ α : Type} {b M s : ℕ} {w : ℤ} {K : ℝ}

lemma scale_rows [Fintype κ] (X Y : Matrix ι κ ℚ) (c : ℚ)
    (h : ∀ i k, X i k = c * Y i k) : rowRank X ≤ rowRank Y := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hh : X i = c • Y i := funext (h i)
  change X i ∈ Submodule.span ℚ (Set.range (fun j => Y j))
  rw [hh]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem large_cut [Fintype ι] [Fintype κ] (g : Matrix ι κ ℤ) (Z : Matrix ι κ ℚ)
    (hw : 2 ≤ w) (hl : 4 * lg (2+(s:ℝ)) ≤ lg (w:ℝ))
    (hc : 2*((M:ℝ)*(1+(b:ℝ)/lg (w:ℝ))) ≤ s)
    (hz : OnGrid b Z) (hr : rowRank Z ≤ M)
    (he : ∀ i k, |(Z i k : ℝ) + (w:ℝ) * g i k| ≤ 2) :
    rowRank (Z + (w:ℚ) • embed g) ≤ s := by
  have hw' : (0:ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hwq : (w:ℚ) ≠ 0 := by exact_mod_cast (by omega : w ≠ 0)
  have hwn : (w.toNat:ℚ) = (w:ℚ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ w)
  let V : Matrix ι κ ℚ := Matrix.of fun i k => -(Z i k)/(w:ℚ)
  have hv : rowRank V ≤ M := by
    apply le_trans _ hr
    apply scale_rows V Z (-1/(w:ℚ))
    intro i k
    simp only [V,of_apply,div_eq_mul_inv]
    ring
  have hgrid (i : ι) (k : κ) : ∃ z : ℤ, (((2^b*w.toNat:ℕ):ℚ)) * V i k = z := by
    obtain ⟨z,hz'⟩ := hz i k
    refine ⟨-z,?_⟩
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hwn,V,of_apply,Int.cast_neg,← hz']
    field_simp
  have hs (i : ι) (k : κ) : |((embed g - V) i k : ℝ)| ≤ 2/(w:ℝ) := by
    have hv' : ((embed g - V) i k : ℝ) = ((Z i k : ℝ) + (w:ℝ) * g i k) / w := by
      simp only [sub_apply,embed,map_apply,Int.coe_castRingHom,V,of_apply,
        Rat.cast_sub,Rat.cast_div,Rat.cast_neg,Rat.cast_intCast]
      field_simp
      ring
    rw [hv',abs_div,abs_of_pos hw']
    exact div_le_div_of_nonneg_right (he i k) hw'.le
  apply le_trans (scale_rows (Z + (w:ℚ) • embed g) (embed g - V) w ?_)
  · by_contra! h
    obtain ⟨i,k,hn⟩ := rank_minor (embed g - V) (show s+1 ≤ _ from h)
    have hc' := denominator_det (g.submatrix i k) (V.submatrix i k)
      (fun x y => hgrid (i x) (k y)) ((submatrix_rank V i k).trans hv)
    obtain ⟨hu,hgap⟩ := large_gap hw hl hc
    have hD : 0 < (2^b*w.toNat)^M := Nat.pow_pos
      (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
    apply hn
    apply small_vanish _ hD hw' hu (fun x y => hs (i x) (k y)) _ hgap
    rw [Nat.cast_pow]
    exact hc'
  · intro i k
    simp only [add_apply,smul_apply,smul_eq_mul,sub_apply,V,of_apply]
    field_simp
    ring

theorem real_case [Fintype ι] [Fintype α] {T : (ι → α) → ℤ}
    (h : Reading T w K b M) (ht : ∀ x, T x = 0 ∨ T x = 1)
    (hw : 2 ≤ w) (hk : 1 ≤ K)
    (hl : 4 * lg (2+(s:ℝ)) ≤ lg (w:ℝ))
    (hc : 2*((M:ℝ)*(1+(b:ℝ)/lg (w:ℝ))) ≤ s) :
    ∃ X : (ι → α) → ℚ, (∀ x, |(T x : ℝ) - (X x : ℝ)| ≤ 1/K) ∧
      ∀ S : ι → Prop, rowRank (flatten S X) ≤ s := by
  obtain ⟨Z,g,hz,hg,he⟩ := h
  let X (x : ι → α) := Z x + (w:ℚ) * g x
  have herr (x) : |(T x : ℝ) - (X x : ℝ)| ≤ 1/K := by
    simpa only [X,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,sub_add_eq_sub_sub] using he x
  have hbound (x) : |(Z x : ℝ) + (w:ℝ) * g x| ≤ 2 := by
    have h₁ := abs_le.mp ((he x).trans (one_div_le_one_div_of_le (by norm_num) hk))
    rcases ht x with h' | h' <;> rw [h'] at h₁ <;> norm_num at h₁ <;>
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨X,herr,fun S => large_cut (flatten S g) (flatten S Z) hw hl hc
    (fun x y => hg (join S x y)) (border_cut Z hz S) (fun x y => hbound (join S x y))⟩

end TensorLimits.ErrorMinor
