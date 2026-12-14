import Binary.Model
import Review.Converse

/-!
# The obstruction from a nonsingular binary slice

The restriction to x₁ = … = x_d is the zero-one lift of A. On that
slice the rational sum Z + E is integral and equals A modulo two.
A nonzero determinant over the two-element field therefore forces
full rational rank. A minor of E then measures the rank shortfall.
-/

namespace Discovery.Binary
open ArithmeticBlock Matrix

private theorem rank_sum_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℚ) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Choose independent rows, then independent columns in the resulting matrix. -/
private theorem full_minor {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) :
    ∃ f g : Fin A.rank → Fin N, (A.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨κ, u, hu, hspan, hli⟩ := exists_linearIndependent' ℚ A.row
  letI := Fintype.ofInjective u hu
  have hc : Fintype.card κ = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := u ∘ e
  let B := A.submatrix f id
  have hi : LinearIndependent ℚ B.row := hli.comp e e.injective
  have hr : B.rank = A.rank := by rw [hi.rank_matrix, Fintype.card_fin]
  obtain ⟨ι, v, hv, hspan', hli'⟩ := exists_linearIndependent' ℚ B.col
  letI := Fintype.ofInjective v hv
  have hc' : Fintype.card ι = A.rank := by
    exact (finrank_span_eq_card hli').symm.trans
      (by rw [hspan', ← B.rank_eq_finrank_span_cols, hr])
  let e' := (Fintype.equivFinOfCardEq hc').symm
  let g := v ∘ e'
  have hj : LinearIndependent ℚ (A.submatrix f g).col := hli'.comp e' e'.injective
  exact ⟨f, g, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hj))⟩

private theorem full_rank_mod_two {N : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (R : Matrix (Fin N) (Fin N) ℚ)
    (h : ∀ i j, ∃ t : ℤ, R i j = t ∧ (t : ZMod 2) = A i j) :
    R.rank = N := by
  choose f hf hm using h
  let C : Matrix (Fin N) (Fin N) ℤ := Matrix.of f
  have hC : C.map (fun i => (i : ZMod 2)) = A := by
    ext i j
    exact hm i j
  have hdet : C.det ≠ 0 := by
    have hu : (C.det : ZMod 2) = A.det := by rw [Int.cast_det, hC]
    intro h0
    rw [h0, Int.cast_zero] at hu
    exact ha hu.symm
  have hQ : R = C.map (fun i => (i : ℚ)) := by
    ext i j
    exact hf i j
  have hunit : IsUnit R.det := by
    rw [hQ, ← Int.cast_det, isUnit_iff_ne_zero]
    exact_mod_cast hdet
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hunit), Fintype.card_fin]

private theorem binary_lift : ∀ a : ZMod 2, (if a = 1 then (1 : ZMod 2) else 0) = a := by
  decide

/-- The resulting square error minor has size at least the rank shortfall.
The product matrix restricted to the same rows and columns still has rank at most M. -/
theorem slice {N n d M b q : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hd : 1 ≤ d) (hq : 1 ≤ q)
    (HW : Wireless A n d M b q) (hm : M < N) :
    ∃ (r : ℕ) (_ : N ≤ M+r) (_ : r ≤ N) (E Z : Matrix (Fin r) (Fin r) ℚ),
      E.det ≠ 0 ∧ (∀ i j, |E i j| ≤ ((2:ℚ)^(q+(d+1)*n))⁻¹) ∧
      (∀ i j, OnGrid b (Z i j)) ∧ (∀ i j, OnGrid 0 (E i j + Z i j)) ∧ Z.rank ≤ M := by
  obtain ⟨u,v,G,E,hpoint,_⟩ := HW
  let U : Matrix (Fin N) (Fin M) ℚ := Matrix.of fun i t => ∏ _ : Fin d, u t i
  let B : Matrix (Fin M) (Fin N) ℚ := Matrix.of v
  let F : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j => E (fun _ => i) j
  have hw (i j : Fin N) :
      ∃ t : ℤ, (U*B + F) i j = t ∧ (t : ZMod 2) = A i j := by
    obtain ⟨he,_,⟨w,hw⟩,_⟩ := hpoint (fun _ => i) j
    have htest : (∀ _ : Fin d, A i j = 1) ↔ A i j = 1 :=
      ⟨fun H => H ⟨0, hd⟩, fun h => fun _ => h⟩
    have he' : ((if A i j = 1 then 1 else 0 : ℤ) : ℚ) =
        (U*B) i j + (2:ℚ)^q * w + F i j := by
      simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero, Matrix.mul_apply,
        Matrix.of_apply, U, B, F, target, htest, hw] using he
    refine ⟨(if A i j = 1 then 1 else 0) - 2^q*w, ?_, ?_⟩
    · rw [Matrix.add_apply, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, he']
      ring
    · have htwo : (2:ZMod 2) = 0 := by decide
      push_cast
      rw [htwo, zero_pow (by omega : q ≠ 0), zero_mul, sub_zero]
      exact binary_lift _
  have hN : 0 < F.rank ∧ N ≤ M + F.rank := by
    have hsum := rank_sum_le (U*B) F
    rw [full_rank_mod_two A ha _ hw] at hsum
    have hZ := (Matrix.rank_mul_le_left U B).trans U.rank_le_width
    omega
  obtain ⟨f,g,hfg⟩ := full_minor F
  refine ⟨F.rank,hN.2,F.rank_le_width,F.submatrix f g,(U*B).submatrix f g,hfg,?_,?_,?_,?_⟩
  · intro i j
    exact (hpoint (fun _ => f i) (g j)).2.2.2
  · intro i j
    exact (hpoint (fun _ => f i) (g j)).2.1
  · intro i j
    obtain ⟨t,ht,_⟩ := hw (f i) (g j)
    refine ⟨t,?_⟩
    rw [pow_zero, one_mul, add_comm]
    exact ht
  · rw [Matrix.submatrix_mul U B f id g Function.bijective_id]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

private theorem grid_rigidity {b h : ℕ} {Z E : ℚ} (hb : b < h)
    (hz : OnGrid b Z) (hy : OnGrid 0 (E + Z)) (he : |E| ≤ ((2:ℚ)^h)⁻¹) :
    E = 0 := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨y,hy⟩ := hy
  rw [pow_zero, one_mul] at hy
  let u := 2^b*y-z
  have hu : (u:ℚ) = (2:ℚ)^b * E := by
    unfold u
    push_cast
    rw [← hy, mul_add, hz, add_sub_cancel_right]
  have hbound : |(u:ℚ)| < 1 := by
    rw [hu, abs_mul, abs_of_pos (by positivity : (0:ℚ)<2^b)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity))
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) hb
  have hint : |u| < (1:ℤ) := by exact_mod_cast hbound
  rw [abs_lt] at hint
  have hu0 : u = 0 := by omega
  rw [hu0, Int.cast_zero] at hu
  exact (mul_eq_zero.mp hu.symm).resolve_left (by positivity)

/-- Precision below the pointwise tolerance forces the entire rank cost. -/
theorem below {N n d M b q : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hb : b < q+(d+1)*n) (H : Wireless A n d M b q) :
    N ≤ M := by
  by_contra! hm
  obtain ⟨r, hlow, _, E, _, hne, he, hz, hy, _⟩ := slice A ha hd hq H hm
  have hzero : E = 0 := by
    ext i j
    exact grid_rigidity hb (hz i j) (hy i j) (he i j)
  have hr : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  apply hne
  rw [hzero, Matrix.det_zero]
  exact hr

/-- Exact integer form of bM ≥ (N−M)(q+(k−1/2)n) when M < N.
The difference on naturals is truncated at zero. -/
theorem finite_converse {N n d M b q : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hN : N ≤ 2^n) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (H : Wireless A n d M b q) :
    (2*q + (2*d+1)*n)*(N-M) ≤ 2*(b*M) := by
  by_cases hm : M < N
  · obtain ⟨r, hlow, hupp, E, Z, hne, he, hz, hy, hr⟩ := slice A ha hd hq H hm
    have hb := Review.size_bound E (hupp.trans hN) hne (Review.minor_grid E Z hz hy hr)
      he (Review.gram_bound E)
    apply le_trans (Nat.mul_le_mul_left _ (show N-M ≤ r by omega))
    nlinarith only [hb]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hm), mul_zero]
    exact Nat.zero_le _

/-- For positive n, fewer than N products require combined budget strictly
above log₂ N. The inequality is written before taking logarithms. -/
theorem strict_budget {N n d M b q : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hN : N ≤ 2^n) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hn : 0 < n) (hm : M < N) (H : Wireless A n d M b q) :
    q*N < M*(q+b) := by
  have h := finite_converse A ha hN hd hq H
  have hx : 0 < (2*d+1)*n*(N-M) := by
    have : 0 < N-M := by omega
    positivity
  have hw : q*(N-M) + q*M = q*N := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hm.le]
  nlinarith only [h, hw, hx]

/-- Uniform over the entire range with any saving in the number of products. -/
theorem uniform_lower {N n d M b q : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hN : N ≤ 2^n) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hm : M < N) (H : Wireless A n d M b q) :
    N * (q+n) ≤ 2*(b*M) := by
  have hb : q+(d+1)*n ≤ b := by
    by_contra! h
    exact (not_le_of_gt hm) (below A ha hd hq h H)
  have h0 : q + n ≤ b := by nlinarith
  have h1 := Nat.mul_le_mul_right M h0
  have h2 := finite_converse A ha hN hd hq H
  have h3 : 2*(q+n) ≤ 2*q + (2*d+1)*n := by nlinarith
  have h4 := (Nat.mul_le_mul_right (N-M) h3).trans h2
  have h5 : (q+n)*(N-M) ≤ b*M := by nlinarith only [h4]
  calc
    _ = (q+n)*(M+(N-M)) := by rw [Nat.add_sub_of_le hm.le, mul_comm]
    _ ≤ _ := by rw [Nat.mul_add]; omega

end Discovery.Binary
