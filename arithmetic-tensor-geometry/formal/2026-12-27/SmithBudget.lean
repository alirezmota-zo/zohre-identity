import SmithConverse
import Binary.Precision

/-!
# Arbitrary binary tables and the finite upper budget

The rectangular encoder adapts the original Binary.Construction.block_rows and
construction to a family indexed by an arbitrary selected column set K, at
higher accuracy H. The rest recombines the selected columns and proves the
normalized estimates. Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace SmithWireless
open SmithColumns Discovery Discovery.Binary Discovery.ArithmeticBlock Discovery.Upper Finset

/-- CRT labels for all blocks. Unused slots are filled with zeros. -/
theorem chosen_rows {K : Type} {N M L d s : ℕ} (A : Table N) (a : K → Fin N) (f : K ↪ Fin M × Fin L)
    (p : Fin L → ℕ) (hi : Function.Injective p)
    (hp : ∀ j, Nat.Prime (p j)) (hs : ∀ j, p j ≤ 2^s) :
    ∃ u : Fin M → Fin N → ℕ, ∀ (x : Fin d → Fin N) (y : K),
      (∏ i, u (f y).1 (x i)) ≤ 2^(s*L*d) ∧
      (∏ i, u (f y).1 (x i)) ≡ (if ∀ i, A (x i) (a y) = 1 then 1 else 0) [MOD p (f y).2] := by
  let C := fun z => Function.extend f (fun y => A z (a y)) (fun _ => (0 : ZMod 2))
  choose u hsize hrow using fun (m : Fin M) (a : Fin N) =>
    row_pattern p hi hp (fun j => C a (m,j) = 1)
  have hcell (z : Fin N) (y : K) :
      u (f y).1 z ≡ (if A z (a y) = 1 then 1 else 0) [MOD p (f y).2] := by
    simpa only [C, Prod.eta, f.injective.extend_apply] using hrow (f y).1 z (f y).2
  refine ⟨u, fun x y => ⟨?_, ?_⟩⟩
  · have hb : (∏ j, p j) ≤ 2^(s*L) := by
      calc
        _ ≤ ∏ _j : Fin L, 2^s :=
          prod_le_prod (fun j _ => Nat.zero_le _) (fun j _ => hs j)
        _ = 2^(s*L) := by simp [pow_mul]
    calc
      _ ≤ ∏ _i : Fin d, 2^(s*L) :=
        prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => (hsize _ _).le.trans hb)
      _ = 2^(s*L*d) := by simp [pow_mul]
  · by_cases h : ∀ i, A (x i) (a y) = 1
    · rw [if_pos h]
      refine prod_induction _ (fun z => z ≡ 1 [MOD p (f y).2]) ?_ (Nat.ModEq.refl _) ?_
      · intro a b ha hb
        simpa only [one_mul] using ha.mul hb
      · intro i _
        simpa only [if_pos (h i)] using hcell (x i) y
    · rw [if_neg h, Nat.modEq_zero_iff_dvd]
      obtain ⟨i, hi'⟩ := not_forall.mp h
      have hdiv := hcell (x i) y
      rw [if_neg hi', Nat.modEq_zero_iff_dvd] at hdiv
      exact dvd_trans hdiv (dvd_prod_of_mem _ (mem_univ i))


def schedule (μ H q M d : ℕ) : ℕ :=
  H + 1 + (2*(H+q+2)+1)*Binary.blockLength μ M*d

theorem encoded {K : Type} [Fintype K] {N n d q M H : ℕ} (A : Table N) (a : K → Fin N)
    (hN : Fintype.card K ≤ 2^n) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hm : 1 ≤ M) (hm' : M ≤ Fintype.card K) (hh : n ≤ H) :
    ∃ (U : Fin M → Fin N → ℚ) (V : Fin M → K → ℚ) (G E : (Fin d → Fin N) → K → ℚ),
    ∀ x y, let Z := ∑ m, (∏ i, U m (x i))*V m y
           target A x (a y) = Z + G x y + E x y ∧ OnGrid (schedule (Fintype.card K) H q M d) Z ∧
             Divisible q (G x y) ∧ |E x y| ≤ ((2:ℚ)^H)⁻¹ := by
  obtain ⟨hcap, _, hl⟩ := block_bounds hm hm'
  let L := Binary.blockLength (Fintype.card K) M
  let t := H + q + 2
  have ht : 4 ≤ t := by unfold t; omega
  have hlt : L ≤ 2^(t-1) := (hl.trans hN).trans
    (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
  obtain ⟨p, hinj, hp⟩ := prime_supply ht hlt
  have hc : Fintype.card K ≤ Fintype.card (Fin M × Fin L) := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using hcap
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨u, hu⟩ := chosen_rows (d := d) A a f p hinj (fun i => (hp i).1) (fun i => (hp i).2.2)
  have hlarge (j : Fin L) : 2^(H+q+1) ≤ p j := by
    have heq : H+q+1 = t-1 := by unfold t; omega
    rw [heq]
    exact (hp j).2.1
  choose v hv using fun j => round_entry (w := (2*t+1)*L*d) (hlarge j)
  let U := fun m a => (u m a : ℚ)
  let V := fun m y => if (f y).1 = m then v (f y).2 else 0
  have entry (x : Fin d → Fin N) (y : K) : ∃ G E : ℚ,
      let Z := ∑ m, (∏ i, U m (x i))*V m y
      target A x (a y) = Z + G + E ∧ OnGrid (schedule (Fintype.card K) H q M d) Z ∧
        Divisible q G ∧ |E| ≤ ((2:ℚ)^H)⁻¹ := by
    have hz : (∑ m, (∏ i, U m (x i))*V m y) =
        (∏ i, U (f y).1 (x i))*v (f y).2 := by
      unfold V
      simp_rw [mul_ite, mul_zero]
      rw [Fintype.sum_ite_eq]
    dsimp only
    rw [hz]
    obtain ⟨hsize,hres⟩ := hu x y
    have step := hv (f y).2 _ _ hsize (by split <;> decide) hres
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_prod, target, U] using step
  choose G E he using entry
  exact ⟨U,V,G,E,he⟩

theorem canonical {K : Type} [Fintype K] {q : ℕ} (a c : K → ℤ) (x : ℤ)
    (h : (2 : ℤ)^q ∣ x - ∑ i, a i * c i) :
    (2 : ℤ)^q ∣ x - ∑ i, a i * (c i % 2^q) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b + ∑ i, a i * (c i / 2^q), ?_⟩
  have he : (∑ i, a i * c i) =
      (∑ i, a i * (c i % 2^q)) + 2^q * ∑ i, a i * (c i / 2^q) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linarith only [congrArg (fun t => a i * t) (Int.emod_add_mul_ediv (c i) (2^q))]
  linarith only [he,hb]

theorem weighted_error {K : Type} [Fintype K] {n h q : ℕ} (c : K → ℤ) (E : K → ℚ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 2^q) (hn : Fintype.card K ≤ 2^n)
    (he : ∀ i, |E i| ≤ ((2:ℚ)^(h+q+n))⁻¹) :
    |∑ i, (c i : ℚ) * E i| ≤ ((2:ℚ)^h)⁻¹ := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have hu (i : K) : |(c i : ℚ)*E i| ≤ (2:ℚ)^q * ((2:ℚ)^(h+q+n))⁻¹ := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (c i : ℚ) by exact_mod_cast (hc i).1)]
    exact mul_le_mul (by exact_mod_cast (hc i).2) (he i) (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ (2:ℚ)^n * (2^q * ((2:ℚ)^(h+q+n))⁻¹) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = _ := by rw [pow_add, pow_add]; field_simp

theorem recombine {K : Type} [Fintype K] {n h q b : ℕ}
    (x : ℤ) (a c : K → ℤ) (Z G E : K → ℚ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 2^q) (hn : Fintype.card K ≤ 2^n)
    (hd : (2:ℤ)^q ∣ x - ∑ i, a i * c i)
    (he : ∀ i, (a i : ℚ) = Z i + G i + E i ∧ OnGrid b (Z i) ∧
      Divisible q (G i) ∧ |E i| ≤ ((2:ℚ)^(h+q+n))⁻¹) :
    ∃ F R : ℚ, (x : ℚ) = (∑ i, (c i : ℚ) * Z i) + F + R ∧
      OnGrid b (∑ i, (c i : ℚ) * Z i) ∧ Divisible q F ∧ |R| ≤ ((2:ℚ)^h)⁻¹ := by
  obtain ⟨g,hg⟩ := hd
  choose u hu using fun i => (he i).2.1
  choose v hv using fun i => (he i).2.2.1
  refine ⟨2^q * (g + ∑ i, (c i:ℚ) * v i), ∑ i, (c i : ℚ) * E i, ?_,
    ⟨∑ i, c i * u i, ?_⟩, ⟨g + ∑ i, c i * v i, by push_cast; rfl⟩,
    weighted_error c E hc hn (fun i => (he i).2.2.2)⟩
  · have hq' := congrArg (fun t : ℤ => (t : ℚ)) hg
    push_cast at hq'
    have hs : ∑ i, (a i : ℚ) * c i = (∑ i, (c i : ℚ) * Z i) +
        2^q * (∑ i, (c i:ℚ) * v i) + ∑ i, (c i : ℚ) * E i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(he i).1, hv]
      ring
    linarith only [hs, hq']
  · rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, ← hu]
    ring

#print axioms chosen_rows
#print axioms encoded
#print axioms canonical
#print axioms weighted_error
#print axioms recombine

/-- The selected columns can be encoded and recombined using this precision. -/
theorem scheduled {N n d q m M : ℕ} (A : Table N) (s : Smith (Lattice A d) m)
    (hN : N ≤ 2^n) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M)
    (hM : M ≤ Fintype.card (Visible s q)) :
    Wireless A n d M (schedule (Fintype.card (Visible s q)) (q+(d+1)*n+q+n) q M d) q := by
  classical
  obtain ⟨K, hK, a, c, hcard, ha, hc⟩ := integer_columns A q s
  have hK' : Fintype.card K ≤ 2^n := by
    exact (Fintype.card_le_of_injective a ha).trans ((Fintype.card_fin N).le.trans hN)
  let h := q+(d+1)*n
  let b := schedule (Fintype.card K) (h+q+n) q M d
  rw [← hcard]
  obtain ⟨U,V,G,E,he⟩ := encoded (d := d) (H := h+q+n) A a hK' hn hq hm
    (hM.trans hcard.ge) (by omega)
  let C (y : Fin N) (i : K) := c y i % (2:ℤ)^q
  let W (m : Fin M) (y : Fin N) := ∑ i, (C y i : ℚ) * V m i
  let Z (x : Fin d → Fin N) (i : K) := ∑ m, (∏ j, U m (x j))*V m i
  have hpoint (x : Fin d → Fin N) (y : Fin N) : ∃ F R : ℚ,
      let z := ∑ m, (∏ j, U m (x j))*W m y
      target A x y = z + F + R ∧ OnGrid b z ∧ Divisible q F ∧ |R| ≤ ((2:ℚ)^h)⁻¹ := by
    have hd := canonical (fun i => incidence A d (a i) x) (c y) (incidence A d y x) (hc x y)
    have hC (i : K) : 0 ≤ C y i ∧ C y i ≤ (2:ℤ)^q :=
      ⟨Int.emod_nonneg _ (by positivity), (Int.emod_lt_of_pos _ (by positivity)).le⟩
    have hz : (∑ m, (∏ j, U m (x j))*W m y) = ∑ i, (C y i : ℚ)*Z x i := by
      simp only [W, Z, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    dsimp only
    rw [hz, ← incidence_cast]
    refine recombine (h := h) (q := q) (b := b) (incidence A d y x)
      (fun i => incidence A d (a i) x) (C y) (Z x) (G x) (E x) hC hK' hd ?_
    intro i
    rw [incidence_cast]
    exact he x i
  choose F R hh using hpoint
  exact ⟨U,W,F,R,hh,energy (q := q) hN R (fun x y => (hh x y).2.2.2)⟩

theorem schedule_le {μ M d q n : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hm : 1 ≤ M) (hM : M ≤ μ) :
    let h := q+(d+1)*n
    M*(h + schedule μ (h+q+n) q M d) ≤ (12*d+3)*μ*h := by
  intro h
  have hd' : n ≤ d*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hd
  have hH : h + (h+q+n+1) ≤ 3*h := by dsimp only [h]; linarith
  have hs : 2*(h+q+n+q+2)+1 ≤ 6*h := by dsimp only [h]; linarith
  have hL := (block_bounds hm hM).2.1
  unfold schedule
  calc
    _ = (h + (h+q+n+1))*M + (2*(h+q+n+q+2)+1)*(Binary.blockLength μ M*M)*d := by ring
    _ ≤ (3*h)*μ + (6*h)*(2*μ)*d :=
      Nat.add_le_add (Nat.mul_le_mul hH hM) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hL))
    _ = _ := by ring

/-- An unconditional Smith count for the actual incidence lattice. -/
def smithCount {N : ℕ} (A : Table N) (d q : ℕ) : ℕ :=
  Fintype.card (Visible ((Lattice A d).smithNormalForm (Pi.basisFun ℤ _)).2 q)

theorem exact_threshold {N n d M b q : ℕ} (A : Table N)
    (hb : b < q+(d+1)*n) :
    Wireless A n d M b q ↔ smithCount A d q ≤ M :=
  threshold A ((Lattice A d).smithNormalForm (Pi.basisFun ℤ _)).2 hb

theorem endpoint_zero {N k n M q : ℕ} (A : Table N) (hM : smithCount A (k-1) q ≤ M) :
    bMin A k n q M = 0 := by
  have hh : 0 ∈ feasibleBits A k n q M :=
    wireless_upper A ((Lattice A (k-1)).smithNormalForm (Pi.basisFun ℤ _)).2 hM
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hh)

/-- Finite normalized window at the attained minimum. Covers singular matrices. -/
theorem sharp_window {N k n q M : ℕ} (A : Table N) (hN : N ≤ 2^n)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M)
    (hM : M ≤ smithCount A (k-1) q) :
    let h := q+k*n
    let μ := smithCount A (k-1) q
    let b := bMin A k n q M
    IsLeast (feasibleBits A k n q M) b ∧
    ((2*k-1)*μ + M)*h ≤ 2*k*M*(h+b) ∧
    M*(h+b) ≤ (12*k-9)*μ*h ∧ (M < μ → h ≤ b) := by
  intro h μ b
  let s := ((Lattice A (k-1)).smithNormalForm (Pi.basisFun ℤ _)).2
  have hw : schedule μ (q+(k-1+1)*n+q+n) q M (k-1) ∈ feasibleBits A k n q M :=
    scheduled A s hN hn hq hm hM
  have hl : IsLeast (feasibleBits A k n q M) b :=
    ⟨Nat.sInf_mem ⟨_,hw⟩, fun _ hi => Nat.sInf_le hi⟩
  refine ⟨hl, normalized A s hN hk hM hl.1, ?_, ?_⟩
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
    exact (not_le.mpr hlt) ((exact_threshold A he).mp hl.1)

#print axioms scheduled
#print axioms schedule_le
#print axioms exact_threshold
#print axioms endpoint_zero
#print axioms sharp_window
end SmithWireless
