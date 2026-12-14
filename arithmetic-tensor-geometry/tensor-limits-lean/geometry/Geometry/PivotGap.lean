import Geometry.PivotDepth
import Geometry.MinorDraw
import Geometry.MinorDepth
import Geometry.Normalize
import Mathlib.LinearAlgebra.Matrix.RowCol

/-! The diagonal specialization that gives the Cramer gaps. -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset Walsh Isolation
open scoped Classical

variable {q s d R : ℕ}

theorem high_ratio {x y : ℚ} (hx : Local x) (hy : Local y) {i j : ℤ} (h : i+d < j) :
    Deep (d+1) ((2^j*(1+2*y))/(2^i*(1+2*x))) := by
  have hu : Local ((1+2*x)⁻¹) := by
    simpa using Normalize.local_iff.mpr (Normalize.local_iff.mp hx).unit.2
  let n := j-i-((d+1:ℕ):ℤ)
  have hn : 0 ≤ n := by unfold n; omega
  refine ⟨2^n * (1+2*y) * (1+2*x)⁻¹,
    ((Local.two.zpow n hn).mul (Local.one.add (Local.two.mul hy))).mul hu,?_⟩
  have he : (2:ℚ)^j = 2^(d+1) * 2^n * 2^i := by
    rw [← zpow_natCast, ← zpow_add₀ (by decide : (2:ℚ) ≠ 0), ← zpow_add₀ (by decide : (2:ℚ) ≠ 0)]
    congr 1
    unfold n
    omega
  rw [he,div_eq_mul_inv,mul_inv]
  have hp : (2:ℚ)^i ≠ 0 := zpow_ne_zero _ (by decide)
  field_simp

def loads (p : Fin s → Tag q) (k : Fin q) := ∑ i, bit (p i k)

lemma loads_le (p : Fin s → Tag q) (k : Fin q) : 0 ≤ loads p k ∧ loads p k ≤ s := by
  constructor
  · exact sum_nonneg fun i _ => by unfold bit; split <;> simp
  · simpa [loads] using sum_le_sum (s:=univ) (fun i _ =>
      show bit (p i k) ≤ 1 by unfold bit; split <;> simp)

lemma loads_diff (p : Fin s → Tag q) (i : Fin s) (z : Tag q) (hz : z ≠ p i) :
    loads p ≠ loads (Function.update p i z) := by
  intro he
  apply hz
  funext k
  have h := congrFun he k
  unfold loads at h
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ
    (fun j => bit (Function.update p i z j k)) (mem_univ i), Function.update_self] at h
  have hh : (∑ j ∈ univ.erase i, bit (Function.update p i z j k)) =
      ∑ j ∈ univ.erase i, bit (p j k) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hh] at h
  have he := add_right_cancel h
  cases H : z k <;> cases K : p i k <;> simp [bit,H,K] at he ⊢

def charge (w : Draw q R) (z : Tag q) := ∑ k, (w k).val * bit (z k)
def weighted (M : Matrix (Fin s) (Tag q) ℚ) (w : Draw q R) :=
  Matrix.of fun i z => 2^(charge w z) * M i z

lemma pow_sum (f : Fin s → ℤ) : (∏ i, (2:ℚ)^f i) = 2^(∑ i, f i) := by
  induction (univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ (by decide : (2:ℚ) ≠ 0)]

lemma weighted_det (M : Matrix (Fin s) (Tag q) ℚ) (w : Draw q R) (p : Fin s → Tag q) :
    ((weighted M w).submatrix id p).det =
      (2:ℚ)^(∑ k, (w k).val * loads p k) * (M.submatrix id p).det := by
  have hh := det_mul_row (fun i => (2:ℚ)^charge w (p i)) (M.submatrix id p)
  rw [pow_sum] at hh
  have he : (∑ i, charge w (p i)) = ∑ k, (w k).val * loads p k := by
    unfold charge loads
    rw [sum_comm]
    simp only [mul_sum]
  rw [he] at hh
  exact hh

/-- An isolated basis with all Cramer ratios outside the basis
divisible by 2^(d+1). The exponents are nonnegative and below R. -/
theorem choose_basis (M : Matrix (Fin s) (Tag q) ℚ)
    (hM : ∃ p : Fin s → Tag q, (M.submatrix id p).det ≠ 0)
    (hR : q*(2*s*(d+1)) < R) :
    ∃ (w : Draw q R) (p : Fin s → Tag q), Function.Injective p ∧
      IsUnit ((weighted M w).submatrix id p).det ∧
      ∀ i z, z ∉ Set.range p → Deep (d+1)
        ((((weighted M w).submatrix id p).updateCol i (fun k => weighted M w k z)).det /
           ((weighted M w).submatrix id p).det) := by
  let A := {p : Fin s → Tag q // (M.submatrix id p).det ≠ 0}
  obtain ⟨p₀,hp₀⟩ := hM
  choose c u hu he using fun p : A => rat_extract _ p.property
  let m := fun p : A => loads p.val
  obtain ⟨w,hw⟩ := isolate c m (fun p k => loads_le p.val k) hR
  obtain ⟨p,_,hp⟩ := exists_min_image (univ : Finset A) (value c m w) ⟨⟨p₀,hp₀⟩,mem_univ _⟩
  have hf (b : A) : ((weighted M w).submatrix id b.val).det =
      (2:ℚ)^value c m w b * (1+2*u b) := by
    rw [weighted_det,he,value,zpow_add₀ (by decide : (2:ℚ) ≠ 0)]
    unfold m
    ring
  refine ⟨w,p.val,?_,?_,?_⟩
  · intro i j hij
    by_contra h
    exact p.property (det_zero_of_column_eq h (fun k => by simp [hij]))
  · rw [weighted_det]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (zpow_ne_zero _ (by decide)) p.property)
  intro i z hz
  let f := Function.update p.val i z
  have hupdate : ((weighted M w).submatrix id p.val).updateCol i (fun k => weighted M w k z) =
      (weighted M w).submatrix id f := by
    ext j k
    by_cases hk : k = i <;> simp [hk,f]
  rw [hupdate]
  by_cases h : (M.submatrix id f).det = 0
  · rw [weighted_det,h,mul_zero,zero_div]
    exact ⟨0,Local.zero,by simp⟩
  let b : A := ⟨f,h⟩
  have hs := hw p (fun a => hp a (mem_univ _)) b
    (loads_diff _ i z (fun e => hz ⟨i,e.symm⟩))
  change Deep _ (((weighted M w).submatrix id b.val).det / _)
  rw [hf b,hf p]
  exact high_ratio (hu p) (hu b) hs

lemma charge_bound (w : Draw q R) (z : Tag q) : charge w z ≤ ((q*R:ℕ) : ℤ) := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    show (w i).val * bit (z i) ≤ (R:ℤ) by
      have := (w i).isLt
      unfold bit
      split <;> simp)
  simpa [charge] using h

lemma scale_inverse (M : Matrix (Fin s) (Tag q) ℚ)
    (C : Matrix (Tag q) (Fin s) ℚ) (hc : MatLocal C) (he : M * C = 1) (w : Draw q R) :
    ∃ Z, MatLocal Z ∧ weighted M w * Z = (2:ℚ)^(q*R) • (1 : Matrix (Fin s) (Fin s) ℚ) := by
  let m := fun z => ((q*R:ℕ):ℤ) - charge w z
  refine ⟨Matrix.of (fun z i => (2:ℚ)^m z * C z i),?_,?_⟩
  · exact fun z i => (Local.two.zpow _ (sub_nonneg.mpr (charge_bound w z))).mul (hc z i)
  · rw [← he]
    ext i j
    simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,weighted,of_apply,mul_sum]
    apply sum_congr rfl
    intro z _
    have hh : (2:ℚ)^charge w z * 2^m z = 2^(q*R) := by
      rw [← zpow_add₀ (by decide : (2:ℚ) ≠ 0)]
      unfold m
      rw [add_sub_cancel,zpow_natCast]
    rw [← hh]
    ring

lemma diagonal_value (w : Draw q R) (z : Tag q) :
    diag z (fun i => 2^(w i).val) = 2^charge w z := by
  rw [diag,charge,← pow_sum]
  refine prod_congr rfl (fun i _ => ?_)
  cases h : z i <;> simp [bit]

/-- Existence of a projected minor of depth at most (qR+d)r at a
specialization. The right inverse for M and the bounded elementary blocks
of V are the two linear algebra inputs. -/
theorem specialized_minor {r t : ℕ}
    (M : Matrix (Fin s) (Tag q) ℚ) (V : Matrix (Tag q) (Fin t) ℚ)
    (hV : MatLocal V)
    (C : Matrix (Tag q) (Fin s) ℚ) (hc : MatLocal C) (he : M*C = 1)
    (hblock : ∀ p : Fin s → Tag q, Function.Injective p →
      (M.submatrix id p).det ≠ 0 →
      ∃ (L : Matrix (Fin r) (Fin s) ℚ) (U : Matrix (Fin t) (Fin r) ℚ),
        MatLocal L ∧ MatLocal U ∧ L * (rowPicker p * V) * U = (2:ℚ)^d • (1 : Matrix (Fin r) (Fin r) ℚ))
    (hR : q*(2*s*(d+1)) < R) :
    ∃ (f : Fin r → Fin s) (g : Fin r → Fin t) (v : Fin q → ℤ),
      ¬Deep ((q*R+d)*r+1)
        (projected univ (fun i z => M (f i) z) (fun z j => V z (g j)) v).det := by
  have hM : ∃ p : Fin s → Tag q, (M.submatrix id p).det ≠ 0 := by
    by_contra! hbad
    have hh := expand_det M C
    rw [he,det_one] at hh
    simp [hbad] at hh
  obtain ⟨w,p,hp,hd,hgap⟩ := choose_basis M hM hR
  obtain ⟨Z,hz,hz'⟩ := scale_inverse M C hc he w
  have hbase : (M.submatrix id p).det ≠ 0 := by
    intro hh
    exact hd.ne_zero (by rw [weighted_det,hh,mul_zero])
  obtain ⟨L,U,hl,hu,hlu⟩ := hblock p hp hbase
  obtain ⟨f,g,hfg⟩ := pivot_witness (weighted M w) V hV p hp hd hgap Z hz hz' L U hl hu hlu
  refine ⟨f,g,fun i => 2^(w i).val,?_⟩
  have hh : projected univ (fun i z => M (f i) z) (fun z j => V z (g j))
      (fun i => 2^(w i).val) = (weighted M w * V).submatrix f g := by
    ext i j
    simp only [projected,of_apply,submatrix_apply,Matrix.mul_apply,weighted,diagonal_value]
    exact sum_congr rfl (fun z _ => by ring)
  rwa [hh]

/-- One vector of integers in [0,2^(4n)) works for every member of the
list with its own row count, minor order, spacing and perturbation range.
The ordinary block condition and the right inverse assumptions are local
to the individual matrices. -/
theorem simultaneous_projected {ι : Type} [Fintype ι] {n : ℕ}
    (hn : 2 ≤ n) (hq : q ≤ n) (hs : Fintype.card ι ≤ 2^(n+1))
    (s t r d R : ι → ℕ) (hr : ∀ i, r i ≤ n)
    (M : ∀ i, Matrix (Fin (s i)) (Tag q) ℚ)
    (V : ∀ i, Matrix (Tag q) (Fin (t i)) ℚ)
    (hV : ∀ i, MatLocal (V i))
    (C : ∀ i, Matrix (Tag q) (Fin (s i)) ℚ) (hc : ∀ i, MatLocal (C i))
    (he : ∀ i, M i*C i = 1)
    (hblock : ∀ i, ∀ p : Fin (s i) → Tag q, Function.Injective p →
      ((M i).submatrix id p).det ≠ 0 →
      ∃ (L : Matrix (Fin (r i)) (Fin (s i)) ℚ) (U : Matrix (Fin (t i)) (Fin (r i)) ℚ),
        MatLocal L ∧ MatLocal U ∧ L * (rowPicker p * V i) * U =
          (2:ℚ)^d i • (1 : Matrix (Fin (r i)) (Fin (r i)) ℚ))
    (hR : ∀ i, q*(2*s i*(d i+1)) < R i) :
    ∃ w : Draw q (2^(4*n)), ∀ i, ∃ (f : Fin (r i) → Fin (s i)) (g : Fin (r i) → Fin (t i)),
      ¬Deep ((q*R i+d i)*r i+1 + 4*n*r i*q)
        (projected univ (fun j z => M i (f j) z) (fun z k => V i z (g k)) (point w)).det := by
  choose f g v hv using fun i =>
    specialized_minor (M i) (V i) (hV i) (C i) (hc i) (he i) (hblock i) (hR i)
  obtain ⟨w,hw⟩ := select_minors hn hq hs r (fun i => (q*R i+d i)*r i) hr
    (fun _ => univ) (fun i j z => M i (f i j) z) (fun i z k => V i z (g i k))
    (fun i => ⟨v i,hv i⟩)
  exact ⟨w,fun i => ⟨f i,g i,hw i⟩⟩

end TensorLimits.Interpolation
