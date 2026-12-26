import SmithBudget
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-! Section 4, the two further product models. Complex border rank uses
the Euclidean closure of sums of M ordinary complex decomposable tensors.
The output (not the approximating sequences) has rational grid entries.
Formal development assisted by Astra (OpenAI Codex). -/
noncomputable section
namespace SmithBorder
open SmithColumns SmithWireless Discovery Discovery.Binary Discovery.ArithmeticBlock Matrix
variable {N n d M b q : ℕ}
abbrev Flat (N d : ℕ) (K : Type) := Matrix (Fin d → Fin N) (Fin N) K

def products (K : Type) [CommRing K] (M : ℕ) : Set (Flat N d K) :=
  {Z | ∃ (u : Fin M → Fin d → Fin N → K) (v : Fin M → Fin N → K),
    ∀ x y, Z x y = ∑ t, (∏ i, u t i (x i)) * v t y}

inductive Model
  | independent
  | border

def admissible (model : Model) (M : ℕ) (Z : Flat N d ℚ) : Prop :=
  match model with
  | .independent => Z ∈ products ℚ M
  | .border => Z.map (Rat.castHom ℂ) ∈ closure (products ℂ M)

theorem complex_limit {Z : Flat N d ℚ} {model : Model} (h : admissible model M Z) :
    Z.map (Rat.castHom ℂ) ∈ closure (products ℂ M) := by
  cases model with
  | border => exact h
  | independent =>
    obtain ⟨u,v,he⟩ := h
    apply subset_closure
    refine ⟨fun t i x => u t i x, fun t y => v t y, ?_⟩
    intro x y
    change (Z x y : ℂ) = _
    rw [he]
    push_cast
    rfl

theorem limit_minor {Z : Flat N d ℚ} {model : Model} (h : admissible model M Z)
    {r : ℕ} (f : Fin r → (Fin d → Fin N)) (g : Fin r → Fin N) (hr : M < r) :
    (Z.submatrix f g).det = 0 := by
  let C := {D : Flat N d ℂ | (D.submatrix f g).det = 0}
  have hc : IsClosed C := isClosed_eq
    ((continuous_id.matrix_submatrix f g).matrix_det) continuous_const
  have hi : products ℂ M ⊆ C := by
    rintro D ⟨u,v,he⟩
    let U : Matrix (Fin r) (Fin M) ℂ := Matrix.of fun x t => ∏ i, u t i (f x i)
    let B : Matrix (Fin M) (Fin r) ℂ := Matrix.of fun t y => v t (g y)
    have heq : D.submatrix f g = U*B := by
      ext i j
      rw [Matrix.submatrix_apply, he, Matrix.mul_apply]
      rfl
    change (D.submatrix f g).det = 0
    rw [heq]
    by_contra hne
    have hu := Matrix.rank_of_isUnit (U*B) ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hne))
    rw [Fintype.card_fin] at hu
    exact hr.not_ge (hu ▸ ((Matrix.rank_mul_le_left U B).trans U.rank_le_width))
  have hz := closure_minimal hi hc (complex_limit h)
  apply (Rat.castHom ℂ).injective
  rw [map_zero, RingHom.map_det]
  exact hz

theorem flat_rank {Z : Flat N d ℚ} {model : Model} (h : admissible model M Z) :
    Z.rank ≤ M := by
  obtain ⟨f,g,hn⟩ := full_minor Z
  exact le_of_not_gt fun hr => hn (limit_minor h f g hr)

theorem restricted_rank {Z : Flat N d ℚ} {model : Model} (h : admissible model M Z)
    {r : ℕ} (f : Fin r → (Fin d → Fin N)) (g : Fin r → Fin N) :
    (Z.submatrix f g).rank ≤ M := by
  obtain ⟨i,j,hn⟩ := full_minor (Z.submatrix f g)
  rw [Matrix.submatrix_submatrix] at hn
  exact le_of_not_gt fun hr => hn (limit_minor h _ _ hr)

def feasible (model : Model) (A : Table N) (n d M b q : ℕ) : Prop :=
  ∃ (Z : Flat N d ℚ) (G E : (Fin d → Fin N) → Fin N → ℚ), admissible model M Z ∧
    ∀ x y, target A x y = Z x y + G x y + E x y ∧
      OnGrid b (Z x y) ∧ Divisible q (G x y) ∧ |E x y| ≤ ((2 : ℚ)^(q+(d+1)*n))⁻¹

theorem of_shared {A : Table N} (model : Model) (h : Wireless A n d M b q) :
    feasible model A n d M b q := by
  obtain ⟨u,v,G,E,hp,_⟩ := h
  let Z : Flat N d ℚ := Matrix.of fun x y => ∑ t, (∏ i, u t (x i)) * v t y
  have hi : admissible .independent M Z := ⟨fun t _ => u t,v,fun _ _ => rfl⟩
  exact ⟨Z,G,E,by cases model; exact hi; exact complex_limit hi,hp⟩

#print axioms complex_limit
#print axioms limit_minor
#print axioms flat_rank
#print axioms restricted_rank
#print axioms of_shared
end SmithBorder
