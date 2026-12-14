import Binary.Tools

/-!
# A product representation for arbitrary binary incidence tensors

Only the final input selects a block. Each first-site integer records
membership in every column of that block by its residue at a different
prime. The product reduces to one precisely on common membership.
-/

namespace Discovery.Binary
open ArithmeticBlock Upper Finset

/-- Two coprime products suffice to encode an entire row of binary data.
The chosen representative is strictly below the product of all primes. -/
theorem row_pattern {L : ℕ} (p : Fin L → ℕ) (hi : Function.Injective p)
    (hp : ∀ j, Nat.Prime (p j)) (P : Fin L → Prop) [DecidablePred P] :
    ∃ u : ℕ, u < ∏ j, p j ∧ ∀ j, u ≡ (if P j then 1 else 0) [MOD p j] := by
  let yes := univ.filter P
  let no := univ.filter (fun j => ¬ P j)
  have co : (∏ j ∈ yes, p j).Coprime (∏ j ∈ no, p j) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hai
    apply Nat.coprime_prod_right_iff.mpr
    intro j hbj
    apply (Nat.coprime_primes (hp i) (hp j)).mpr
    intro h
    exact (mem_filter.mp hbj).2 (hi h ▸ (mem_filter.mp hai).2)
  let u := Nat.chineseRemainder co 1 0
  refine ⟨u.val, ?_, fun j => ?_⟩
  · have hu := Nat.chineseRemainder_lt_mul co 1 0
      (prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero))
      (prod_ne_zero_iff.mpr (fun i _ => (hp i).ne_zero))
    exact hu.trans_eq (prod_filter_mul_prod_filter_not univ P p)
  · by_cases hj : P j
    · rw [if_pos hj]
      exact Nat.ModEq.of_dvd (dvd_prod_of_mem p (mem_filter.mpr ⟨mem_univ _, hj⟩)) u.property.1
    · rw [if_neg hj]
      exact Nat.ModEq.of_dvd (dvd_prod_of_mem p (mem_filter.mpr ⟨mem_univ _, hj⟩)) u.property.2

/-- CRT labels for all blocks. Unused slots are filled with zeros. -/
theorem block_rows {N M L d s : ℕ} (A : Table N) (f : Fin N ↪ Fin M × Fin L)
    (p : Fin L → ℕ) (hi : Function.Injective p)
    (hp : ∀ j, Nat.Prime (p j)) (hs : ∀ j, p j ≤ 2^s) :
    ∃ u : Fin M → Fin N → ℕ, ∀ (x : Fin d → Fin N) (y : Fin N),
      (∏ i, u (f y).1 (x i)) ≤ 2^(s*L*d) ∧
      (∏ i, u (f y).1 (x i)) ≡ (if ∀ i, A (x i) y = 1 then 1 else 0) [MOD p (f y).2] := by
  let C := fun a => Function.extend f (A a) (fun _ => (0 : ZMod 2))
  choose u hsize hrow using fun (m : Fin M) (a : Fin N) =>
    row_pattern p hi hp (fun j => C a (m,j) = 1)
  have hcell (a y : Fin N) :
      u (f y).1 a ≡ (if A a y = 1 then 1 else 0) [MOD p (f y).2] := by
    simpa only [C, Prod.eta, f.injective.extend_apply] using hrow (f y).1 a (f y).2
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
  · by_cases h : ∀ i, A (x i) y = 1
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

/-- The same precision as for the diagonal works for every binary table,
including singular tables. Only the last-site coefficient is gated. -/
theorem construction {N n d q M : ℕ} (A : Table N) (hN : N ≤ 2^n)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 1 ≤ q) (hm : 1 ≤ M) (hm' : M ≤ N) :
    Wireless A n d M (precision N n d q M) q ∧
    precision N n d q M * M ≤ safeConstant d * N * (q+n) := by
  obtain ⟨hcap, hL, hl⟩ := block_bounds hm hm'
  refine ⟨?_, schedule_cost hn hd hq hm' hL⟩
  let L := blockLength N M
  let h := q + (d+1)*n
  let t := h + q + 2
  have hh : n ≤ h := by unfold h; nlinarith
  have ht : 4 ≤ t := by unfold t; omega
  have hlt : L ≤ 2^(t-1) := (hl.trans hN).trans
    (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
  obtain ⟨p, hinj, hp⟩ := prime_supply ht hlt
  have hc : Fintype.card (Fin N) ≤ Fintype.card (Fin M × Fin L) := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using hcap
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨u, hu⟩ := block_rows (d := d) A f p hinj (fun i => (hp i).1) (fun i => (hp i).2.2)
  have hlarge (j : Fin L) : 2^(h+q+1) ≤ p j := by
    have heq : h+q+1 = t-1 := by unfold t; omega
    rw [heq]
    exact (hp j).2.1
  choose v hv using fun j => round_entry (w := (2*t+1)*L*d) (hlarge j)
  let U := fun m a => (u m a : ℚ)
  let V := fun m y => if (f y).1 = m then v (f y).2 else 0
  have entry (x : Fin d → Fin N) (y : Fin N) : ∃ G E : ℚ,
      let Z := ∑ m, (∏ i, U m (x i))*V m y
      target A x y = Z + G + E ∧ OnGrid (precision N n d q M) Z ∧
        Divisible q G ∧ |E| ≤ ((2:ℚ)^(q+(d+1)*n))⁻¹ := by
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
  refine ⟨U,V,G,E,he,?_⟩
  exact energy (q := q) hN E (fun x y => (he x y).2.2.2)

end Discovery.Binary
