import SmithWireless

/-!
# Sharp threshold and precision converse for the full flattening

The rank, minor and grid arguments adapt Binary.Converse of the original
supplement by replacing its square slice with a rectangular flattening
and using the Smith lift bound. Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace SmithWireless
open SmithColumns Discovery Discovery.Binary Discovery.ArithmeticBlock Matrix

theorem rank_sum_le {N : ℕ} {X : Type} [Fintype X] (A B : Matrix X (Fin N) ℚ) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Choose independent rows, then independent columns in the resulting matrix. -/
theorem full_minor {N : ℕ} {X : Type} [Fintype X] (A : Matrix X (Fin N) ℚ) :
    ∃ (f : Fin A.rank → X) (g : Fin A.rank → Fin N), (A.submatrix f g).det ≠ 0 := by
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

theorem grid_rigidity {b h : ℕ} {Z E : ℚ} (hb : b < h)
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

theorem slice {N n d M b q m : ℕ} (A : Table N) (s : Smith (Lattice A d) m)
    (HW : Wireless A n d M b q) :
    ∃ (r : ℕ) (_ : Fintype.card (Visible s q) ≤ M+r) (_ : r ≤ N)
      (E Z : Matrix (Fin r) (Fin r) ℚ),
      E.det ≠ 0 ∧ (∀ i j, |E i j| ≤ ((2:ℚ)^(q+(d+1)*n))⁻¹) ∧
      (∀ i j, OnGrid b (Z i j)) ∧ (∀ i j, OnGrid 0 (E i j + Z i j)) ∧ Z.rank ≤ M := by
  obtain ⟨u,v,G,E,hpoint,_⟩ := HW
  let U : Matrix (Fin d → Fin N) (Fin M) ℚ := Matrix.of fun x t => ∏ i, u t (x i)
  let B : Matrix (Fin M) (Fin N) ℚ := Matrix.of v
  let F : Matrix (Fin d → Fin N) (Fin N) ℚ := Matrix.of E
  choose c hc using fun x y => (hpoint x y).2.2.1
  let w := fun y x => incidence A d y x - (2:ℤ)^q*c x y
  have hw (x : Fin d → Fin N) (y : Fin N) : (U*B + F) x y = (w y x : ℚ) := by
    obtain ⟨he, _, _, _⟩ := hpoint x y
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [U,B,F,Matrix.of_apply,w,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      incidence_cast,he,hc]
    ring
  have hmod (y : Fin N) : reduce q (incidence A d y) = reduce q (w y) := by
    funext x
    change (incidence A d y x : ZMod (2^q)) = (w y x : ZMod (2^q))
    unfold w
    rw [Int.cast_sub, Int.cast_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((2:ℤ)^q) _).mpr (by simp), zero_mul, sub_zero]
  have hsum : Fintype.card (Visible s q) ≤ (U*B + F).rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hh : (U*B + F).col = rational ∘ w := by funext i j; exact hw j i
    rw [hh]
    exact lift_rank q s hmod
  have hZ := (Matrix.rank_mul_le_left U B).trans (U.rank_le_card_width.trans (Fintype.card_fin M).le)
  have hlow : Fintype.card (Visible s q) ≤ M + F.rank :=
    (hsum.trans (rank_sum_le _ _)).trans (Nat.add_le_add_right hZ _)
  obtain ⟨f,g,hfg⟩ := full_minor F
  refine ⟨F.rank,hlow,F.rank_le_card_width.trans (Fintype.card_fin N).le,F.submatrix f g,(U*B).submatrix f g,hfg,?_,?_,?_,?_⟩
  · intro i j
    exact (hpoint (f i) (g j)).2.2.2
  · intro i j
    exact (hpoint (f i) (g j)).2.1
  · intro i j
    refine ⟨w (g j) (f i),?_⟩
    rw [pow_zero, one_mul, add_comm]
    exact hw _ _
  · rw [Matrix.submatrix_mul U B f id g Function.bijective_id]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Exact threshold for arbitrary binary A in the shared-factor model. -/
theorem threshold {N n d M b q m : ℕ} (A : Table N) (s : Smith (Lattice A d) m)
    (hb : b < q+(d+1)*n) :
    Wireless A n d M b q ↔ Fintype.card (Visible s q) ≤ M := by
  refine ⟨?_, wireless_upper A s⟩
  intro H
  by_contra! hm
  obtain ⟨r, hlow, _, E, _, hne, he, hz, hy, _⟩ := slice A s H
  have hzero : E = 0 := by
    ext i j
    exact grid_rigidity hb (hz i j) (hy i j) (he i j)
  have hr : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  apply hne
  rw [hzero, Matrix.det_zero]
  exact hr

/-- Integer form of bM ≥ (h−n/2)(μ−M), including the endpoint. -/
theorem precision_lower {N n d M b q m : ℕ} (A : Table N) (s : Smith (Lattice A d) m)
    (hN : N ≤ 2^n) (H : Wireless A n d M b q) :
    (2*q + (2*d+1)*n)*(Fintype.card (Visible s q)-M) ≤ 2*(b*M) := by
  obtain ⟨r, hlow, hupp, E, Z, hne, he, hz, hy, hr⟩ := slice A s H
  have hb := Review.size_bound E (hupp.trans hN) hne (Review.minor_grid E Z hz hy hr)
    he (Review.gram_bound E)
  apply le_trans (Nat.mul_le_mul_left _ (show Fintype.card (Visible s q)-M ≤ r by omega))
  nlinarith only [hb]

/-- The normalized lower price at any feasible precision for arbitrary A. -/
theorem normalized {N k n q M b m : ℕ} (A : Table N) (s : Smith (Lattice A (k-1)) m)
    (hN : N ≤ 2^n) (hk : 2 ≤ k) (hM : M ≤ Fintype.card (Visible s q))
    (hw : Wireless A n (k-1) M b q) :
    let h := q+k*n
    let μ := Fintype.card (Visible s q)
    ((2*k-1)*μ + M)*h ≤ 2*k*M*(h+b) := by
  intro h μ
  have hc := precision_lower A s hN hw
  rw [show 2*(k-1)+1 = 2*k-1 by omega] at hc
  have hl : (2*k-1)*h ≤ k*(2*q+(2*k-1)*n) := by
    dsimp only [h]
    linarith only [Nat.mul_le_mul_right q (Nat.sub_le (2*k) 1)]
  have hs : (2*k-1)*h*(μ-M) ≤ k*(2*(b*M)) := by
    apply le_trans (Nat.mul_le_mul_right (μ-M) hl)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left k hc
  have hd : (2*k-1)*μ+M = (2*k-1)*(μ-M)+2*k*M := by
    have he : μ-M+M = μ := Nat.sub_add_cancel hM
    have h1 : 2*k-1+1 = 2*k := by omega
    linarith only [congrArg ((2*k-1) * ·) he, congrArg (· * M) h1]
  rw [hd]
  linarith only [hs]

#print axioms rank_sum_le
#print axioms full_minor
#print axioms grid_rigidity
#print axioms slice
#print axioms threshold
#print axioms precision_lower
#print axioms normalized
end SmithWireless
