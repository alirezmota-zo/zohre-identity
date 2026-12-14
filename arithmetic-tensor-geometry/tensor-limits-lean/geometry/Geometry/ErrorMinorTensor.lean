import Geometry.ErrorMinorCuts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix

/-! The rank conclusion of Corollary 6.3 simultaneously for all cuts.
Vanishing minors pass from an ordinary product sum to its complex closure.
Only the final tensor is required to be rational or on a grid. -/
noncomputable section
namespace TensorLimits.ErrorMinor
open Matrix Finset Module
open scoped Classical

variable {α ι : Type} {b M p : ℕ} {K U : ℝ} {w : ℤ}

def join (S : ι → Prop) (x : {i // S i} → α) (y : {i // ¬ S i} → α) (i : ι) : α :=
  if h : S i then x ⟨i,h⟩ else y ⟨i,h⟩

def flatten {R : Type} (S : ι → Prop) (T : (ι → α) → R) :
    Matrix ({i // S i} → α) ({i // ¬ S i} → α) R :=
  Matrix.of (fun x y => T (join S x y))

lemma factor_rank {X Y : Type} [Fintype Y] (P : Matrix X (Fin M) ℂ)
    (Q : Matrix (Fin M) Y ℂ) : rowRank (P*Q) ≤ M := by
  let V := Submodule.span ℂ (Set.range (fun i => Q i))
  have hV : finrank ℂ V ≤ M := by
    simpa only [Fintype.card_fin] using (finrank_range_le_card (R:=ℂ) (fun i => Q i))
  refine le_trans (Submodule.finrank_mono ?_) hV
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  have hm : (P*Q) x = ∑ i, P x i • Q i := by
    funext y
    simp [Matrix.mul_apply,Finset.sum_apply]
  change (P*Q) x ∈ V
  rw [hm]
  exact Submodule.sum_mem _ fun i _ =>
    V.smul_mem (P x i) (Submodule.subset_span ⟨i,rfl⟩)

variable [Fintype ι] [Fintype α]

def products (P : Fin M → ι → α → ℂ) (x : ι → α) : ℂ :=
  ∑ t, ∏ i, P t i (x i)

def Border (Z : (ι → α) → ℚ) (M : ℕ) : Prop :=
  (fun x => (Z x : ℂ)) ∈ closure (Set.range (products (α:=α) (ι:=ι) (M:=M)))

lemma product_cut (P : Fin M → ι → α → ℂ) (S : ι → Prop) :
    rowRank (flatten S (products P)) ≤ M := by
  let A : Matrix ({i // S i} → α) (Fin M) ℂ :=
    Matrix.of (fun x t => ∏ i, if h : S i then P t i (x ⟨i,h⟩) else 1)
  let B : Matrix (Fin M) ({i // ¬ S i} → α) ℂ :=
    Matrix.of (fun t y => ∏ i, if h : S i then 1 else P t i (y ⟨i,h⟩))
  have h : flatten S (products P) = A * B := by
    ext x y
    simp only [flatten,of_apply,products,Matrix.mul_apply,A,B]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : S i <;> simp [join,h]
  rw [h]
  exact factor_rank A B

theorem border_cut (Z : (ι → α) → ℚ) (hz : Border Z M) (S : ι → Prop) :
    rowRank (flatten S Z) ≤ M := by
  by_contra! h
  obtain ⟨f,g,hne⟩ := rank_minor (flatten S Z) (show M+1 ≤ _ from h)
  let H : ((ι → α) → ℂ) → ℂ := fun T => ((flatten S T).submatrix f g).det
  have hcont : Continuous H := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact continuous_apply (join S (f i) (g j))
  have ha : Set.range (products (α:=α) (ι:=ι) (M:=M)) ⊆ {T | H T = 0} := by
    rintro _ ⟨P,rfl⟩
    by_contra ht
    have hm := submatrix_rank (flatten S (products P)) f g
    have he := full_rowRank ((flatten S (products P)).submatrix f g) ht
    have hp := product_cut P S
    omega
  have hh : H (fun x => (Z x : ℂ)) = 0 :=
    closure_minimal ha (isClosed_eq hcont continuous_const) hz
  have hc := ((Rat.castHom ℂ).map_det ((flatten S Z).submatrix f g)).trans hh
  exact hne (Rat.cast_eq_zero.mp hc)

def Reading (T : (ι → α) → ℤ) (w : ℤ) (K : ℝ) (b M : ℕ) :=
  ∃ (Z : (ι → α) → ℚ) (g : (ι → α) → ℤ), Border Z M ∧
    (∀ x, ∃ z : ℤ, (2:ℚ)^b * Z x = z) ∧
    ∀ x, |(T x : ℝ) - (Z x : ℝ) - (w:ℝ) * g x| ≤ 1/K

def cutDimension (T : (ι → α) → ℤ) (F : Type) [Field F] (S : ι → Prop) :=
  rowRank ((flatten S T).map (Int.castRingHom F))

theorem corollary_6_3_all_cuts {T : (ι → α) → ℤ} (h : Reading T w K b M)
    (hk : 1 < K) (hU : 2 + 2*U ≤ K) (hc : (M:ℝ)*(1 + (b:ℝ)/lg K) ≤ U)
    (F : Type) [Field F] (hw : (w:F) = 0) (S : ι → Prop) :
    (cutDimension T F S : ℝ) ≤ 2*U := by
  obtain ⟨Z,g,hz,hg,he⟩ := h
  exact corollary_6_3_cut (F:=F) (flatten S T) (flatten S g) (flatten S Z) hw hk hU hc
    (fun x y => hg (join S x y)) (border_cut Z hz S) (fun x y => he (join S x y))

theorem corollary_6_3_exact_cuts {T : (ι → α) → ℤ} (h : Reading T w K b M)
    (hk : 1 < K) (hb : (b:ℝ) < lg K)
    (F : Type) [Field F] (hw : (w:F) = 0) (S : ι → Prop) :
    cutDimension T F S ≤ M := by
  obtain ⟨Z,g,hz,hg,he⟩ := h
  exact cut_rank_exact (F:=F) (flatten S T) (flatten S g) (flatten S Z) hw hk hb
    (fun x y => hg (join S x y)) (border_cut Z hz S) (fun x y => he (join S x y))

end TensorLimits.ErrorMinor
