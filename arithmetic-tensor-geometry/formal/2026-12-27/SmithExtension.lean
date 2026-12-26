import SmithBorder

/-! Section 4, Smith threshold and cost bounds in the two additional models.
This adapts the earlier shared-table proofs in SmithConverse and SmithBudget.
The lower bound uses only rank of the rational flattening and its restrictions.
The shared constructions give feasible outputs in each model.
Formal development assisted by Astra (OpenAI Codex). -/
noncomputable section
namespace SmithBorder
open SmithColumns SmithWireless Discovery Discovery.Binary Discovery.ArithmeticBlock Matrix

theorem slice (model : Model) {N n d M b q m : ℕ} (A : Table N) (s : Smith (Lattice A d) m)
    (HW : feasible model A n d M b q) :
    ∃ (r : ℕ) (_ : Fintype.card (Visible s q) ≤ M+r) (_ : r ≤ N)
      (E Z : Matrix (Fin r) (Fin r) ℚ),
      E.det ≠ 0 ∧ (∀ i j, |E i j| ≤ ((2:ℚ)^(q+(d+1)*n))⁻¹) ∧
      (∀ i j, OnGrid b (Z i j)) ∧ (∀ i j, OnGrid 0 (E i j + Z i j)) ∧ Z.rank ≤ M := by
  obtain ⟨Z,G,E,had,hpoint⟩ := HW
  let F : Matrix (Fin d → Fin N) (Fin N) ℚ := Matrix.of E
  choose c hc using fun x y => (hpoint x y).2.2.1
  let w := fun y x => incidence A d y x - (2:ℤ)^q*c x y
  have hw (x : Fin d → Fin N) (y : Fin N) : (Z + F) x y = (w y x : ℚ) := by
    obtain ⟨he, _, _, _⟩ := hpoint x y
    rw [Matrix.add_apply]
    simp only [F,Matrix.of_apply,w,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      incidence_cast,he,hc]
    ring
  have hmod (y : Fin N) : reduce q (incidence A d y) = reduce q (w y) := by
    funext x
    change (incidence A d y x : ZMod (2^q)) = (w y x : ZMod (2^q))
    unfold w
    rw [Int.cast_sub, Int.cast_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((2:ℤ)^q) _).mpr (by simp), zero_mul, sub_zero]
  have hsum : Fintype.card (Visible s q) ≤ (Z + F).rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hh : (Z + F).col = rational ∘ w := by funext i j; exact hw j i
    rw [hh]
    exact lift_rank q s hmod
  have hZ := flat_rank had
  have hlow : Fintype.card (Visible s q) ≤ M + F.rank :=
    (hsum.trans (rank_sum_le _ _)).trans (Nat.add_le_add_right hZ _)
  obtain ⟨f,g,hfg⟩ := full_minor F
  refine ⟨F.rank,hlow,F.rank_le_card_width.trans (Fintype.card_fin N).le,F.submatrix f g,Z.submatrix f g,hfg,?_,?_,?_,?_⟩
  · intro i j
    exact (hpoint (f i) (g j)).2.2.2
  · intro i j
    exact (hpoint (f i) (g j)).2.1
  · intro i j
    refine ⟨w (g j) (f i),?_⟩
    rw [pow_zero, one_mul, add_comm]
    exact hw _ _
  · exact restricted_rank had f g

/-- Exact threshold for arbitrary binary A for independent rational tables and complex border rank. -/
theorem threshold (model : Model) {N n d M b q m : ℕ} (A : Table N) (s : Smith (Lattice A d) m)
    (hb : b < q+(d+1)*n) :
    feasible model A n d M b q ↔ Fintype.card (Visible s q) ≤ M := by
  refine ⟨?_,fun hm => of_shared model (wireless_upper A s hm)⟩
  intro H
  by_contra! hm
  obtain ⟨r, hlow, _, E, _, hne, he, hz, hy, _⟩ := slice model A s H
  have hzero : E = 0 := by
    ext i j
    exact grid_rigidity hb (hz i j) (hy i j) (he i j)
  have hr : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  apply hne
  rw [hzero, Matrix.det_zero]
  exact hr

/-- Integer form of bM ≥ (h−n/2)(μ−M), including the endpoint. -/
theorem precision_lower (model : Model) {N n d M b q m : ℕ} (A : Table N) (s : Smith (Lattice A d) m)
    (hN : N ≤ 2^n) (H : feasible model A n d M b q) :
    (2*q + (2*d+1)*n)*(Fintype.card (Visible s q)-M) ≤ 2*(b*M) := by
  obtain ⟨r, hlow, hupp, E, Z, hne, he, hz, hy, hr⟩ := slice model A s H
  have hb := Review.size_bound E (hupp.trans hN) hne (Review.minor_grid E Z hz hy hr)
    he (Review.gram_bound E)
  apply le_trans (Nat.mul_le_mul_left _ (show Fintype.card (Visible s q)-M ≤ r by omega))
  nlinarith only [hb]

/-- The normalized lower price at any feasible precision for arbitrary A. -/
theorem normalized (model : Model) {N k n q M b m : ℕ} (A : Table N) (s : Smith (Lattice A (k-1)) m)
    (hN : N ≤ 2^n) (hk : 2 ≤ k) (hM : M ≤ Fintype.card (Visible s q))
    (hw : feasible model A n (k-1) M b q) :
    let h := q+k*n
    let μ := Fintype.card (Visible s q)
    ((2*k-1)*μ + M)*h ≤ 2*k*M*(h+b) := by
  intro h μ
  have hc := precision_lower model A s hN hw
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

def bitsSet {N : ℕ} (model : Model) (A : Table N) (k n q M : ℕ) : Set ℕ :=
  {b | feasible model A n (k-1) M b q}

def minBits {N : ℕ} (model : Model) (A : Table N) (k n q M : ℕ) : ℕ :=
  sInf (bitsSet model A k n q M)

theorem exact_threshold (model : Model) {N n d M b q : ℕ} (A : Table N)
    (hb : b < q+(d+1)*n) :
    feasible model A n d M b q ↔ smithCount A d q ≤ M :=
  threshold model A ((Lattice A d).smithNormalForm (Pi.basisFun ℤ _)).2 hb

theorem endpoint_zero (model : Model) {N k n M q : ℕ} (A : Table N) (hM : smithCount A (k-1) q ≤ M) :
    minBits model A k n q M = 0 := by
  have hh : 0 ∈ bitsSet model A k n q M :=
    of_shared model (wireless_upper A ((Lattice A (k-1)).smithNormalForm (Pi.basisFun ℤ _)).2 hM)
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hh)

/-- Finite normalized window at the attained minimum. Covers singular matrices. -/
theorem sharp_window (model : Model) {N k n q M : ℕ} (A : Table N) (hN : N ≤ 2^n)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M)
    (hM : M ≤ smithCount A (k-1) q) :
    let h := q+k*n
    let μ := smithCount A (k-1) q
    let b := minBits model A k n q M
    IsLeast (bitsSet model A k n q M) b ∧
    ((2*k-1)*μ + M)*h ≤ 2*k*M*(h+b) ∧
    M*(h+b) ≤ (12*k-9)*μ*h ∧ (M < μ → h ≤ b) := by
  intro h μ b
  let s := ((Lattice A (k-1)).smithNormalForm (Pi.basisFun ℤ _)).2
  have hw : schedule μ (q+(k-1+1)*n+q+n) q M (k-1) ∈ bitsSet model A k n q M :=
    of_shared model (scheduled A s hN hn hq hm hM)
  have hl : IsLeast (bitsSet model A k n q M) b :=
    ⟨Nat.sInf_mem ⟨_,hw⟩, fun _ hi => Nat.sInf_le hi⟩
  refine ⟨hl, normalized model A s hN hk hM hl.1, ?_, ?_⟩
  · have hu := schedule_le (q := q) hn (show 1 ≤ k-1 by omega) hm hM
    dsimp only at hu
    have he := Nat.sub_add_cancel (show 1 ≤ k by omega)
    rw [he, show 12*(k-1)+3 = 12*k-9 by omega] at hu
    have hmin := hl.2 hw
    rw [he] at hmin
    exact (Nat.mul_le_mul_left M (Nat.add_le_add_left hmin h)).trans hu
  · intro hlt
    by_contra! hb
    have he : b < q+(k-1+1)*n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact hb
    exact (not_le.mpr hlt) ((exact_threshold model A he).mp hl.1)


#print axioms slice
#print axioms threshold
#print axioms precision_lower
#print axioms normalized
#print axioms exact_threshold
#print axioms endpoint_zero
#print axioms sharp_window
end SmithBorder
