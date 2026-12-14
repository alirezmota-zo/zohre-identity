import Geometry.LocalRows
import TensorLimits.LocalRatios
import Mathlib.Data.Rat.Cast.Order

/-! Recovery of every projected module from zero tests and ratios of minors.
We choose a largest nonsingular minor in the restricted matrix. Keeping its
columns fixed, we minimise the valuation among all row tuples. -/
noncomputable section
namespace TensorLimits.RatioPivot
open Finset Matrix
open TensorLimits.LocalRatios hiding Prime
open scoped Classical
variable {r s k a : ℕ} {p : ℤ}

def proj (A : Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r)) (y : (↥I → ℚ)) :=
  ∃ x : Fin s → ℚ, ∀ i : ↥I, y i = ∑ j, A i.val j * x j

lemma dominating {X : Type} [Fintype X] (hp : LocalRatios.Prime p) (d : X → ℚ)
    (x : X) (hx : d x ≠ 0) :
    ∃ u : X, d u ≠ 0 ∧ ∀ t, Integral p (d t / d u) := by
  let good (y : X) := univ.filter fun t => Integral p (d t / d y)
  let S := univ.filter fun t => d t ≠ 0
  obtain ⟨u,hu,hmax⟩ := exists_max_image S (fun y => (good y).card)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hu' := (mem_filter.mp hu).2
  refine ⟨u,hu',?_⟩
  intro t
  by_contra he
  have ht : d t ≠ 0 := fun h => he (by rw [h,zero_div]; exact Integral.zero hp)
  obtain ⟨z,hz,hz'⟩ := (integral_or_inverse hp _).resolve_left he
  have he' : Integral p (d u / d t) := by
    have h : d u / d t = p * z := by
      have fg := congrArg (fun q : ℚ => d u / d t * q) hz'
      dsimp only at fg
      rw [← mul_assoc,div_mul_div_cancel₀ ht,div_self hu',one_mul,mul_one] at fg
      exact fg.symm
    rw [h]
    exact (Integral.int hp p).mul hp hz
  apply (hmax t (mem_filter.mpr ⟨mem_univ _, ht⟩)).not_gt
  apply card_lt_card
  constructor
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hw := ((mem_filter.mp hj).2).mul hp he'
    rwa [div_mul_div_cancel₀ hu'] at hw
  · intro h
    apply he
    exact (mem_filter.mp (h (show t ∈ good t from mem_filter.mpr
      ⟨mem_univ _,by rw [div_self ht]; exact Integral.one hp⟩))).2

variable {I : Finset (Fin r)}

def sub (A : Matrix (Fin r) (Fin s) ℚ) (u : Fin k → ↥I) (v : Fin k → Fin s) :=
  A.submatrix (fun i => (u i).val) v

lemma size_bound {A : Matrix (Fin r) (Fin s) ℚ} {u : Fin k → ↥I} {v : Fin k → Fin s}
    (h : (sub A u v).det ≠ 0) : k ≤ r := by
  have hi : Function.Injective (fun i => (u i).val) := by
    intro i j he
    by_contra hn
    apply h
    apply det_zero_of_row_eq hn
    funext l
    change (u i).val = (u j).val at he
    simp [sub,he]
  simpa using Fintype.card_le_of_injective _ hi

def full (A : Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r)) (k : ℕ) :=
  ∀ (t : Fin (k+1) → ↥I) (w : Fin (k+1) → Fin s), (sub A t w).det = 0

theorem select (hp : LocalRatios.Prime p) (A : Matrix (Fin r) (Fin s) ℚ)
    (I : Finset (Fin r)) :
    ∃ (k : ℕ) (u : Fin k → ↥I) (v : Fin k → Fin s),
    k ≤ r ∧ (sub A u v).det ≠ 0 ∧ full A I k ∧
      ∀ t : Fin k → ↥I, Integral p ((sub A t v).det / (sub A u v).det) := by
  let S := (range (r+1)).filter fun l =>
    ∃ (t : Fin l → ↥I) (w : Fin l → Fin s), (sub A t w).det ≠ 0
  have hs : S.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Fin.elim0,Fin.elim0,?_⟩⟩
    rw [det_isEmpty]
    exact one_ne_zero
  obtain ⟨l,hl,hmax⟩ := exists_max_image S id hs
  obtain ⟨u,v,h⟩ := (mem_filter.mp hl).2
  obtain ⟨t,ht,hdom⟩ := dominating hp (fun u' => (sub A u' v).det) u h
  refine ⟨l,t,v,size_bound h,ht,?_,hdom⟩
  intro t' w
  by_contra hh
  have hb := size_bound hh
  have hf : l+1 ≤ l := hmax _ (mem_filter.mpr ⟨mem_range.mpr (by omega),t',w,hh⟩)
  omega

def border (U : Matrix (Fin k) (Fin k) ℚ) (b v : Fin k → ℚ) (z : ℚ) :=
  fromBlocks U (of fun i (_ : Unit) => b i) (of fun (_ : Unit) i => v i)
    (of fun (_ _ : Unit) => z)

lemma extend_row (U : Matrix (Fin k) (Fin k) ℚ) (b v : Fin k → ℚ) (z u : ℚ)
    (c : Fin k → ℚ) (hU : U.det ≠ 0) (h : (border U b v z).det = 0)
    (hc : U *ᵥ c = u • b) : v ⬝ᵥ c = u * z := by
  let B : Matrix (Fin k) Unit ℚ := of fun i _ => b i
  let C : Matrix (Fin k) Unit ℚ := of fun i _ => c i
  let V : Matrix Unit (Fin k) ℚ := of fun _ i => v i
  let D : Matrix Unit Unit ℚ := of fun _ _ => z
  let E : Matrix Unit Unit ℚ := of fun _ _ => u
  have hb : U * (-C) + B * E = 0 := by
    rw [Matrix.mul_neg]
    ext i j
    simp only [add_apply,neg_apply,zero_apply,Matrix.mul_apply,B,C,E,of_apply,
      Fintype.sum_unique]
    have ht := congrFun hc i
    simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at ht
    rw [ht,mul_comm (b i),neg_add_cancel]
  have ht : ((fromBlocks U B V D) * (fromBlocks (1 : Matrix (Fin k) (Fin k) ℚ)
      (-C) (0 : Matrix Unit (Fin k) ℚ) E)).det = 0 := by
    rw [det_mul]
    change (border U b v z).det * _ = 0
    rw [h,zero_mul]
  rw [fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,add_zero,hb,
    det_fromBlocks_zero₁₂,det_unique (n:=Unit)] at ht
  have hs := (mul_eq_zero.mp ht).resolve_left hU
  rw [Matrix.mul_neg] at hs
  simp only [add_apply,neg_apply,Matrix.mul_apply,V,C,D,E,of_apply,
    Fintype.sum_unique] at hs
  unfold dotProduct
  rw [mul_comm u z]
  exact (neg_add_eq_zero.mp hs)


variable (A : Matrix (Fin r) (Fin s) ℚ) (u : Fin k → ↥I) (v : Fin k → Fin s)

lemma border_zero (hf : full A I k) (i : ↥I) (j : Fin s) :
    (border (sub A u v)ᵀ (fun a => A i.val (v a)) (fun a => A (u a).val j)
      (A i.val j)).det = 0 := by
  let t : Fin k ⊕ Unit → ↥I := Sum.elim u (fun _ => i)
  let w : Fin k ⊕ Unit → Fin s := Sum.elim v (fun _ => j)
  let e : Fin (k+1) ≃ (Fin k ⊕ Unit) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let B := A.submatrix (fun a => (t a).val) w
  have hb : border (sub A u v)ᵀ (fun a => A i.val (v a)) (fun a => A (u a).val j)
      (A i.val j) = Bᵀ := by
    ext a b
    cases a <;> cases b <;> rfl
  rw [hb, det_transpose, ← det_submatrix_equiv_self e B]
  exact hf (t ∘ e) (w ∘ e)

def coeff (i : ↥I) (l : Fin k) :=
  (sub A (Function.update u l i) v).det / (sub A u v).det

lemma coeff_eq (i : ↥I) (l : Fin k) :
    coeff A u v i l =
      cramer (sub A u v)ᵀ (fun a => A i.val (v a)) l / (sub A u v).det := by
  unfold coeff
  rw [cramer_apply,← det_transpose (sub A (Function.update u l i) v)]
  congr 2
  ext a b
  by_cases hb : b = l
  · subst b
    simp [sub]
  · simp [sub,hb]

lemma expand (hu : (sub A u v).det ≠ 0) (hf : full A I k) (i : ↥I) (j : Fin s) :
    A i.val j = ∑ l, coeff A u v i l * A (u l).val j := by
  have hne : (sub A u v)ᵀ.det ≠ 0 := by rwa [det_transpose]
  have he := extend_row _ _ _ _ _ _ hne (border_zero A u v hf i j)
    (mulVec_cramer _ _)
  rw [det_transpose] at he
  apply mul_right_cancel₀ hu
  rw [sum_mul, mul_comm _ (sub A u v).det, ← he]
  apply sum_congr rfl
  intro l _
  dsimp
  rw [coeff_eq, mul_comm _ (A (u l).val j), mul_assoc,div_mul_cancel₀ _ hu]

lemma free (hu : (sub A u v).det ≠ 0) (z : Fin k → ℚ) :
    ∃ y, proj A I y ∧ ∀ l, y (u l) = z l := by
  let c := (sub A u v).det⁻¹ • cramer (sub A u v) z
  have he : sub A u v *ᵥ c = z := by
    unfold c
    rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hu,one_smul]
  let x := fun j : Fin s => ∑ l, if j = v l then c l else 0
  refine ⟨fun i => ∑ j, A i.val j * x j, ⟨x,fun _ => rfl⟩,?_⟩
  intro l
  dsimp only [x]
  simp_rw [mul_sum]
  rw [sum_comm]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  exact congrFun he l

lemma linear_univ (c z : Fin k → ℚ) :
    linear c z (univ : Finset (Fin k)).toList = ∑ l, c l * z l := by
  have eq (L : List (Fin k)) :
      linear c z L = (L.map (fun i => c i * z i)).sum := by
    induction L with
    | nil => rfl
    | cons i is ih => simp [linear,ih]
  rw [eq,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]

theorem pivots (hu : (sub A u v).det ≠ 0) (hf : full A I k) :
    Pivots (proj A I) (univ : Finset (Fin k)).toList u (coeff A u v) := by
  refine ⟨?_,free A u v hu⟩
  rintro y ⟨x,hx⟩ i
  rw [linear_univ,hx]
  simp_rw [hx, mul_sum]
  rw [sum_comm (γ:=Fin k)]
  apply sum_congr rfl
  intro j _
  rw [expand A u v hu hf i j, sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- For every observed set of rows, the zero pattern and the integral ratios of
minors determine the reduced module. In fact only comparisons of same-sized
minors with the same columns are needed. Neither matrix has a height bound. -/
theorem module_eq (hp : LocalRatios.Prime p) (A B : Matrix (Fin r) (Fin s) ℚ)
    (hz : ∀ k : ℕ, k ≤ r → ∀ (u : Fin k → Fin r) (v : Fin k → Fin s),
      (A.submatrix u v).det = 0 ↔ (B.submatrix u v).det = 0)
    (hr : ∀ k : ℕ, k ≤ r → ∀ (u t : Fin k → Fin r) (v : Fin k → Fin s),
      (A.submatrix u v).det ≠ 0 →
      Integral p ((A.submatrix t v).det / (A.submatrix u v).det) →
      Integral p ((B.submatrix t v).det / (B.submatrix u v).det) ∧
      Cong p a ((A.submatrix t v).det / (A.submatrix u v).det)
        ((B.submatrix t v).det / (B.submatrix u v).det))
    (I : Finset (Fin r)) : InModule p a (proj A I) = InModule p a (proj B I) := by
  obtain ⟨l,t,w,hl,ht,hf,hd⟩ := select hp A I
  have hb : (sub B t w).det ≠ 0 :=
    (hz l hl (fun i => (t i).val) w).not.mp ht
  have hf' : full B I l := by
    intro y z
    by_contra h
    exact h ((hz _ (size_bound h) (fun i => (y i).val) z).mp (hf y z))
  have hA := pivots A t w ht hf
  have hB := pivots B t w hb hf'
  have h₁ (i : ↥I) (j : Fin l) : Integral p (coeff A t w i j) :=
    hd (Function.update t j i)
  have h₂ (i : ↥I) (j : Fin l) :
      Integral p (coeff B t w i j) ∧ Cong p a (coeff A t w i j) (coeff B t w i j) :=
    hr l hl (fun m => (t m).val) (fun m => (Function.update t j i m).val) w ht (h₁ i j)
  funext y
  exact propext ⟨module_transport hp hA hB (fun i j => (h₂ i j).1) (fun i j => (h₂ i j).2),
    module_transport hp hB hA h₁ (fun i j => (h₂ i j).2.symm)⟩

end TensorLimits.RatioPivot
