import Discovery.Alphabet

/-!
# Strict surplus needs no wires

All local products and the two error tensors are rational. The conclusion
below is an explicit existence theorem for every sufficiently large n.
-/

namespace Discovery.Alphabet

open Discovery.Rate Discovery.ArithmeticBlock Filter Topology

noncomputable section

/-- The condition that every input belongs to the same group is an exact
sum of pure local products, with one summand per group. -/
theorem gated_product {d M g N : ℕ} (a : Fin g → ℕ) (h : ℕ)
    (group : Fin N → Fin M) (letter : Fin N → Fin g)
    (x : Fin d → Fin N) (y : Fin N) :
    (∑ t : Fin M,
      (∏ i, if group (x i) = t then (2 : ℚ)^(h * a (letter (x i))) else 0) *
        (if group y = t then ((2 : ℚ)^(h * (d * a (letter y))))⁻¹ else 0)) =
      if ∀ i, group (x i) = group y then simple a h (letter ∘ x) (letter y) else 0 := by
  simp_rw [mul_ite, mul_zero]
  rw [Fintype.sum_ite_eq, Finset.prod_ite_zero, simple_factorization]
  simp only [Finset.mem_univ, forall_true_left, Function.comp_apply, ite_mul, zero_mul]

/-- The order is d+1. A wireless construction is a sum of M local products
with no shared index within any one summand. The last condition is the
squared relative Frobenius error bound, with its denominator cleared. -/
def Wireless (n d M b q : ℕ) : Prop :=
  ∃ (u v : Fin M → Fin (2^n) → ℚ)
    (G E : (Fin d → Fin (2^n)) → Fin (2^n) → ℚ),
    (∀ (x : Fin d → Fin (2^n)) (y : Fin (2^n)),
      let Z := ∑ t, (∏ i, u t (x i)) * v t y
      (if ∀ i, x i = y then (1 : ℚ) else 0) = Z + G x y + E x y ∧
      OnGrid b Z ∧ Divisible q (G x y) ∧ |E x y| ≤ ((2 : ℚ)^(q+(d+1)*n))⁻¹) ∧
    (∑ x, ∑ y, E x y ^ 2) * (2 : ℚ)^((d+2)*n) ≤ (2:ℚ)^n

/-- Enough local labels permit an explicit sum of wireless products. -/
theorem wireless_of_capacity {n k M b q g : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    {a : Fin g → ℕ} (hf : AverageFree (k-1) a) (hu : ∀ z, a z < alphabet n k b q)
    (hcap : 2^n ≤ M*g) : Wireless n (k-1) M b q := by
  have hc : Fintype.card (Fin (2^n)) ≤ Fintype.card (Fin M × Fin g) := by
    simpa only [Fintype.card_fin, Fintype.card_prod] using hcap
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let group := fun i => (f i).1
  let letter := fun i => (f i).2
  let h := q+k*n
  have hinj : Function.Injective (fun i => (group i, letter i)) := f.injective
  have hbound : ∀ z, a z ≤ alphabet n k b q - 1 := fun z => Nat.le_sub_one_of_lt (hu z)
  have hb := cap_budget n k b q hk hq
  have hh : 0 < h := by unfold h; omega
  have hqh : q ≤ h := by unfold h; omega
  let gate := fun (x : Fin (k-1) → Fin (2^n)) y (z : ℚ) =>
    if ∀ i, group (x i) = group y then z else 0
  refine ⟨fun t i => if group i = t then (2:ℚ)^(h * a (letter i)) else 0,
    fun t i => if group i = t then ((2:ℚ)^(h * ((k-1) * a (letter i))))⁻¹ else 0,
    fun x y => gate x y (largeError (exponent a h (letter ∘ x) (letter y))),
    fun x y => gate x y (smallError (exponent a h (letter ∘ x) (letter y))), ?_, ?_⟩
  · intro x y
    dsimp only
    rw [gated_product a h group letter x y, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact projected_blocks hf hbound hb hh hqh group letter hinj x y
  · have hn : Fintype.card (Fin (2^n)) ≤ 2^n := by simp
    have hs : (k-1+1)*n ≤ h := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; unfold h; omega
    have he := projected_relative_error_sq hf hbound hb hh hqh group letter hinj hn hs
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using he

/-- A single exact copy label suffices precisely on the side of the
capacity inequality required below. Only the forward implication is used. -/
theorem capacity_of_one {M g n : ℕ} (hM : 0 < M) (hg : 0 < g)
    (hr : ⌈(blockSize n M : ℝ) / g⌉₊ = 1) : 2^n ≤ M * g := by
  have hgle : blockSize n M ≤ g := by
    have h : ⌈(blockSize n M : ℝ) / g⌉₊ ≤ 1 := hr.le
    rw [Nat.ceil_le, Nat.cast_one, div_le_one (by positivity)] at h
    exact_mod_cast h
  have hmin : 0 < min (M:ℝ) ((2:ℝ)^n) := lt_min (by positivity) (by positivity)
  unfold blockSize at hgle
  rw [Nat.ceil_le, div_le_iff₀ hmin] at hgle
  have hcap := hgle.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg g))
  rw [mul_comm] at hcap
  exact_mod_cast hcap

/-- Strict surplus has an unconditional constructive consequence. Eventually
the entire diagonal has a sum of M rational products meeting both arithmetic
constraints and the squared Euclidean error tolerance. No copying-cost or
cut bound is assumed. -/
theorem eventual_wireless {k : ℕ} {M b q : ℕ → ℕ} {ρ σ : ℝ}
    (hk : 2 ≤ k)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (hy : Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 σ))
    (hsurplus : 1 < ρ + σ)
    (hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ q n ∧ 0 < M n) :
    ∀ᶠ n : ℕ in atTop, Wireless n (k-1) (M n) (b n) (q n) := by
  have hall := fun n : ℕ => exists_large_code hk (positive_cap n k (b n) (q n))
  choose g a hcode using hall
  let P := fun n => blockSize n (M n)
  let r := fun n => ⌈(P n : ℝ) / g n⌉₊
  have hone : ∀ᶠ n : ℕ in atTop, r n = 1 := by
    apply eventual_one_copy (P := P) (g := g) hk (sphereLoss_nonneg k) hm hy hsurplus
    filter_upwards [hpos] with n hn
    exact ⟨hn.1, hn.2, (hcode n).1, rfl, rfl, (hcode n).2.2.2⟩
  filter_upwards [hpos, hone] with n hn hr
  obtain ⟨hg, hf, hu, _⟩ := hcode n
  exact wireless_of_capacity hk hn.1 hf hu (capacity_of_one hn.2 hg hr)

end
end Discovery.Alphabet
