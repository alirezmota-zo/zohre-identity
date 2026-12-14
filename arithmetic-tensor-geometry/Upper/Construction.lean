import Upper.Primes
import Upper.Labels
import Upper.Round
import Upper.Constants

/-!
# Chinese remainder construction for the upper half of Theorem 5.1

Given a block of L labels, take a different large prime for each. CRT
idempotents at the first d sites make their product zero or one modulo the
prime selected by the last site. A single dyadic rational chosen at the last
site works for every tuple in that block. The blocks have disjoint supports.
-/

namespace Discovery.Upper
open ArithmeticBlock Alphabet

/-- Ceiling division by M for a positive number of products. -/
def blockLength (n M : ℕ) := (2^n-1)/M + 1

/-- The exact number of fractional bits used in this construction. -/
def precision (n d q M : ℕ) : ℕ :=
  let h := q + (d+1)*n
  let t := h + q + 2
  h + 1 + (2*t+1)*blockLength n M*d

theorem block_bounds {n M : ℕ} (hm : 1 ≤ M) (hm' : M ≤ 2^n) :
    2^n ≤ M * blockLength n M ∧ blockLength n M * M ≤ 2*2^n ∧
    blockLength n M ≤ 2^n := by
  have hp : 0 < 2^n := Nat.two_pow_pos _
  have hr := Nat.mod_lt (2^n-1) hm
  have hdiv := Nat.mod_add_div (2^n-1) M
  have hs := Nat.div_le_self (2^n-1) M
  unfold blockLength
  rw [mul_comm _ M, Nat.mul_add, mul_one]
  omega

/-- A single product works simultaneously on the entire block. -/
theorem one_block {n d q L : ℕ} (hq : 1 ≤ q) (hl : L ≤ 2^n) :
    let h := q + (d+1)*n
    let t := h + q + 2
    let b := h + 1 + (2*t+1)*L*d
    ∃ u v : Fin L → ℚ, ∀ (x : Fin d → Fin L) (y : Fin L), ∃ G E : ℚ,
      let Z := (∏ i, u (x i))*v y
      (if ∀ i, x i = y then (1:ℚ) else 0) = Z + G + E ∧
        OnGrid b Z ∧ Divisible q G ∧ |E| ≤ ((2:ℚ)^h)⁻¹ := by
  intro h t b
  have hh : n ≤ h := by unfold h; nlinarith
  have ht : 4 ≤ t := by unfold t; omega
  have hlt : L ≤ 2^(t-1) := hl.trans
    (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
  obtain ⟨p, hinj, hp⟩ := prime_supply ht hlt
  obtain ⟨u, hu⟩ := labels (d := d) p hinj (fun i => (hp i).1) (fun i => (hp i).2.2)
  have hlarge (i : Fin L) : 2^(h+q+1) ≤ p i := by
    have heq : h+q+1 = t-1 := by unfold t; omega
    rw [heq]
    exact (hp i).2.1
  choose v hv using fun i => round_entry (w := (2*t+1)*L*d) (hlarge i)
  refine ⟨fun i => (u i : ℚ), v, ?_⟩
  intro x y
  obtain ⟨hsize, hres⟩ := hu x y
  have step := hv y _ _ hsize (by split <;> decide) hres
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_prod] using step

/-- Gate one family of block coefficients by disjoint group indicators. -/
theorem assemble {n M d b q L : ℕ} (hcap : 2^n ≤ M * L)
    (u v : Fin L → ℚ)
    (h : ∀ (x : Fin d → Fin L) (y : Fin L), ∃ G E : ℚ,
      let Z := (∏ i, u (x i))*v y
      (if ∀ i, x i = y then (1:ℚ) else 0) = Z + G + E ∧
        OnGrid b Z ∧ Divisible q G ∧ |E| ≤ ((2:ℚ)^(q+(d+1)*n))⁻¹) :
    Wireless n d M b q := by
  have hc : Fintype.card (Fin (2^n)) ≤ Fintype.card (Fin M × Fin L) := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using hcap
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let g := fun i => (f i).1
  let a := fun i => (f i).2
  let U := fun t i => if g i = t then u (a i) else 0
  let V := fun t i => if g i = t then v (a i) else 0
  have entry (x : Fin d → Fin (2^n)) (y : Fin (2^n)) : ∃ G E : ℚ,
      let Z := ∑ t, (∏ i, U t (x i))*V t y
      (if ∀ i, x i = y then (1:ℚ) else 0) = Z + G + E ∧
        OnGrid b Z ∧ Divisible q G ∧ |E| ≤ ((2:ℚ)^(q+(d+1)*n))⁻¹ := by
    have hz : (∑ t, (∏ i, U t (x i))*V t y) =
        if ∀ i, g (x i) = g y then (∏ i, u (a (x i)))*v (a y) else 0 := by
      unfold V U
      simp_rw [mul_ite, mul_zero]
      rw [Fintype.sum_ite_eq, Finset.prod_ite_zero]
      simp only [Finset.mem_univ, forall_true_left, ite_mul, zero_mul]
    dsimp only
    rw [hz]
    by_cases hg : ∀ i, g (x i) = g y
    · have eqv : (∀ i, x i = y) ↔ (∀ i, a (x i) = a y) :=
        ⟨fun hh i => congrArg a (hh i), fun ha i => f.injective (Prod.ext (hg i) (ha i))⟩
      rw [if_pos hg, if_congr eqv rfl rfl]
      exact h (a ∘ x) (a y)
    · have hne : ¬∀ i, x i = y := fun hh => hg (fun i => congrArg g (hh i))
      rw [if_neg hg, if_neg hne]
      exact ⟨0, 0, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩, by rw [abs_zero]; positivity⟩
  choose G E he using entry
  refine ⟨U,V,G,E,he,?_⟩
  have hs := relative_error_sq (n := n) E (fun x y => (he x y).2.2.2)
    (by simp) (by omega)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hs

/-- A feasible precision and its cost, with no hypotheses on encoders,
curves, ranks, or the existence of suitable sequences of primes. -/
theorem construction {n d q M : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 1 ≤ q) (hm : 1 ≤ M) (hm' : M ≤ 2^n) :
    Wireless n d M (precision n d q M) q ∧
    precision n d q M * M ≤ safeConstant d * 2^n * (q+n) := by
  obtain ⟨hcap, hL, hl⟩ := block_bounds hm hm'
  obtain ⟨u,v,h⟩ := one_block (d := d) hq hl
  exact ⟨assemble hcap u v h, schedule_cost hn hd hq hm' hL⟩

end Discovery.Upper
