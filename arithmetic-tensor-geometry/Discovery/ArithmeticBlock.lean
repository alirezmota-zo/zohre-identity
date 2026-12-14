import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The arithmetic diagonal construction

Write the order as `d + 1` and separate the last input. All tensor
entries, including both errors, are exact rational numbers. In the block
variant, a label is identified by an exact group and an arithmetic letter.
The final theorem constructs all local factors and both errors, including a
quantitative lower bound on the alphabet size from the digit-sphere method.
-/

open Finset

namespace Discovery.ArithmeticBlock

variable {α : Type*} {d h q b M : ℕ}

/-- An equality of the indicated average forces a constant tuple. -/
def AverageFree (d : ℕ) (a : α → ℕ) : Prop :=
  ∀ (x : Fin d → α) (y : α), (∑ i, a (x i)) = d * a y → ∀ i, x i = y

/-- Signed exponent in the arithmetic tensor. -/
def exponent (a : α → ℕ) (h : ℕ) (x : Fin d → α) (y : α) : ℤ :=
  (h : ℤ) * (((∑ i, a (x i) : ℕ) : ℤ) - ((d * a y : ℕ) : ℤ))

def simple (a : α → ℕ) (h : ℕ) (x : Fin d → α) (y : α) : ℚ :=
  (2 : ℚ) ^ exponent a h x y

/-- Formula (5) has one scalar factor for each input. -/
theorem simple_factorization (a : α → ℕ) (h : ℕ) (x : Fin d → α) (y : α) :
    simple a h x y = (∏ i, (2 : ℚ) ^ (h * a (x i))) *
      ((2 : ℚ) ^ (h * (d * a y)))⁻¹ := by
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  unfold simple exponent
  rw [mul_sub, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), div_eq_mul_inv,
    ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast, zpow_natCast]

theorem exponent_range {a : α → ℕ} (ha : ∀ z, a z ≤ M)
    (hb : h * (d * M) ≤ b) (x : Fin d → α) (y : α) :
    -(b : ℤ) ≤ exponent a h x y ∧ exponent a h x y ≤ (b : ℤ) := by
  have hy : h * (d * a y) ≤ b :=
    le_trans (Nat.mul_le_mul_left h (Nat.mul_le_mul_left d (ha y))) hb
  have hx : (∑ i, a (x i)) ≤ d * M := by
    calc
      _ ≤ ∑ _ : Fin d, M := Finset.sum_le_sum fun i _ => ha (x i)
      _ = _ := by simp
  have ht : h * (∑ i, a (x i)) ≤ b := le_trans (Nat.mul_le_mul_left h hx) hb
  unfold exponent
  rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul]
  omega

/-- Only zero, large positive, or large negative exponents are possible. -/
theorem exponent_gap (a : α → ℕ) (h : ℕ) (x : Fin d → α) (y : α) :
    exponent a h x y = 0 ∨ (h : ℤ) ≤ exponent a h x y ∨
      exponent a h x y ≤ -(h : ℤ) := by
  let v : ℤ := (↑(∑ i, a (x i) : ℕ) : ℤ) - ↑(d * a y)
  change (h : ℤ) * v = 0 ∨ (h : ℤ) ≤ (h : ℤ) * v ∨ (h : ℤ) * v ≤ -(h : ℤ)
  rcases lt_trichotomy v 0 with hv | hv | hv
  · right; right
    simpa using mul_le_mul_of_nonneg_left (show v ≤ -1 by omega)
      (show (0 : ℤ) ≤ h by omega)
  · left; simp [hv]
  · right; left
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ v by omega)
      (show (0 : ℤ) ≤ h by omega)

theorem exponent_zero_iff {a : α → ℕ} (ha : AverageFree d a) (hh : 0 < h)
    (x : Fin d → α) (y : α) : exponent a h x y = 0 ↔ ∀ i, x i = y := by
  unfold exponent
  rw [mul_eq_zero, or_iff_right (show (h : ℤ) ≠ 0 by omega), sub_eq_zero, Nat.cast_inj]
  refine ⟨ha x y, ?_⟩
  intro he
  simp [he]

/-- Membership in the dyadic grid, given by an integer witness. -/
def OnGrid (b : ℕ) (z : ℚ) : Prop := ∃ t : ℤ, (2 : ℚ)^b * z = (t : ℚ)

/-- Membership in the coarser grid of multiples of 2^q. -/
def Divisible (q : ℕ) (z : ℚ) : Prop := ∃ t : ℤ, z = (2 : ℚ)^q * (t : ℚ)

theorem onGrid_zpow {e : ℤ} (he : -(b : ℤ) ≤ e) : OnGrid b ((2 : ℚ)^e) := by
  refine ⟨(2 : ℤ)^((b : ℤ) + e).toNat, ?_⟩
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  have hn : 0 ≤ (b : ℤ) + e := by omega
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg hn]

theorem divisible_neg_zpow {e : ℤ} (he : (q : ℤ) ≤ e) :
    Divisible q (-((2 : ℚ)^e)) := by
  refine ⟨-((2 : ℤ) ^ (e - q).toNat), ?_⟩
  push_cast
  rw [mul_neg, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), Int.toNat_of_nonneg (by omega : 0 ≤ e - q)]
  congr 2
  omega

def largeError (e : ℤ) : ℚ := if 0 < e then -(2 : ℚ)^e else 0
def smallError (e : ℤ) : ℚ := if e < 0 then -(2 : ℚ)^e else 0

theorem split_exponent {e : ℤ} (hqh : q ≤ h)
    (he : e = 0 ∨ (h : ℤ) ≤ e ∨ e ≤ -(h : ℤ)) :
    (if e = 0 then (1 : ℚ) else 0) = (2 : ℚ)^e + largeError e + smallError e ∧
      Divisible q (largeError e) ∧ |smallError e| ≤ ((2 : ℚ)^h)⁻¹ := by
  rcases lt_trichotomy e 0 with hn | hz | hp
  · rw [largeError, if_neg (by omega : ¬ 0 < e), smallError, if_pos hn,
      if_neg (by omega : e ≠ 0)]
    refine ⟨by ring, ⟨0, by simp⟩, ?_⟩
    rw [abs_neg, abs_of_pos (by positivity : (0 : ℚ) < 2^e), ← zpow_natCast (2 : ℚ) h,
      ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · subst e
    refine ⟨by simp [largeError, smallError], ⟨0, by simp [largeError]⟩, ?_⟩
    simp only [smallError, lt_self_iff_false, if_false, abs_zero]
    exact inv_nonneg.mpr (by positivity)
  · rw [largeError, if_pos hp, smallError, if_neg (by omega : ¬ e < 0),
      if_neg (by omega : e ≠ 0)]
    refine ⟨by ring, divisible_neg_zpow (by omega), ?_⟩
    rw [abs_zero]
    exact inv_nonneg.mpr (by positivity)

/-- A simple tensor realizes the diagonal modulo the two prescribed errors. -/
theorem rank_one_block [DecidableEq α] {a : α → ℕ} (haf : AverageFree d a)
    (ha : ∀ z, a z ≤ M) (hb : h * (d * M) ≤ b) (hh : 0 < h) (hqh : q ≤ h)
    (x : Fin d → α) (y : α) :
    let e := exponent a h x y
    (if ∀ i, x i = y then (1 : ℚ) else 0) = simple a h x y + largeError e + smallError e ∧
      OnGrid b (simple a h x y) ∧ Divisible q (largeError e) ∧
      |smallError e| ≤ ((2 : ℚ)^h)⁻¹ := by
  obtain ⟨hs, hg, he⟩ := split_exponent hqh (exponent_gap a h x y)
  simp only [exponent_zero_iff haf hh x y] at hs
  exact ⟨hs, onGrid_zpow (exponent_range ha hb x y).1, hg, he⟩

/-- An exact group label selects independent copies of the arithmetic tensor.
Only injectivity of the joint labels is required, so any unused pairs may be deleted. -/
theorem projected_blocks {β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {a : α → ℕ} (haf : AverageFree d a) (ha : ∀ z, a z ≤ M)
    (hb : h * (d * M) ≤ b) (hh : 0 < h) (hqh : q ≤ h)
    (group : β → γ) (letter : β → α)
    (hinj : Function.Injective fun t => (group t, letter t))
    (x : Fin d → β) (y : β) :
    let e := exponent a h (letter ∘ x) (letter y)
    let gate := fun z : ℚ => if ∀ i, group (x i) = group y then z else 0
    let Z := gate (simple a h (letter ∘ x) (letter y))
    (if ∀ i, x i = y then (1 : ℚ) else 0) =
        Z + gate (largeError e) + gate (smallError e) ∧
      OnGrid b Z ∧ Divisible q (gate (largeError e)) ∧
      |gate (smallError e)| ≤ ((2 : ℚ)^h)⁻¹ := by
  dsimp only
  by_cases hg : ∀ i, group (x i) = group y
  · have he : (∀ i, x i = y) ↔ ∀ i, (letter ∘ x) i = letter y := by
      constructor
      · intro hf i
        simp [hf]
      · intro hf i
        exact hinj (Prod.ext (hg i) (hf i))
    simp only [if_pos hg, he]
    exact rank_one_block haf ha hb hh hqh (letter ∘ x) (letter y)
  · have he : ¬ ∀ i, x i = y := fun hf => hg fun i => congrArg group (hf i)
    simp only [if_neg hg, if_neg he]
    refine ⟨by simp, ⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
    rw [abs_zero]
    exact inv_nonneg.mpr (by positivity)

/-- Total squared Frobenius error for any family obeying the entrywise estimate. -/
theorem frobenius_sq {β : Type*} [Fintype β]
    (E : (Fin d → β) → β → ℚ) (hs : ∀ x y, |E x y| ≤ ((2 : ℚ)^h)⁻¹) :
    (∑ x, ∑ y, E x y ^ 2) ≤ (Fintype.card β : ℚ)^(d+1) * (((2 : ℚ)^h)⁻¹)^2 := by
  calc
    _ ≤ ∑ _x : Fin d → β, ∑ _y : β, (((2 : ℚ)^h)⁻¹)^2 := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (E x y)) (hs x y) 2
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, pow_succ, mul_assoc]

/-- For N ≤ 2^n and h ≥ (d+1)n, the squared error is at most N / 2^((d+2)n).
This form also covers the empty label set, avoiding division by N. -/
theorem relative_error_sq {β : Type*} [Fintype β] {n : ℕ}
    (E : (Fin d → β) → β → ℚ) (hs : ∀ x y, |E x y| ≤ ((2 : ℚ)^h)⁻¹)
    (hn : Fintype.card β ≤ 2^n) (hh : (d+1)*n ≤ h) :
    (∑ x, ∑ y, E x y ^ 2) * (2 : ℚ)^((d+2)*n) ≤ (Fintype.card β : ℚ) := by
  let N : ℚ := Fintype.card β
  have hN : N ≤ (2 : ℚ)^n := by unfold N; exact_mod_cast hn
  have hNp : 0 ≤ N := by unfold N; positivity
  have hpow : N ^ d * (2 : ℚ)^((d+2)*n) ≤ ((2 : ℚ)^h)^2 := by
    calc
      _ ≤ ((2 : ℚ)^n)^d * (2 : ℚ)^((d+2)*n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hNp hN d) (by positivity)
      _ = (2 : ℚ)^(n*d+(d+2)*n) := by rw [← pow_mul, pow_add]
      _ ≤ (2 : ℚ)^(h*2) := by
        apply pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
        nlinarith
      _ = _ := pow_mul _ _ _
  calc
    _ ≤ (N^(d+1) * (((2 : ℚ)^h)⁻¹)^2) * (2 : ℚ)^((d+2)*n) :=
      mul_le_mul_of_nonneg_right (frobenius_sq E hs) (by positivity)
    _ = N * ((N^d * (2 : ℚ)^((d+2)*n)) / ((2 : ℚ)^h)^2) := by
      rw [pow_succ, div_eq_mul_inv, inv_pow]
      ring
    _ ≤ N * 1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (by simpa using hpow)) hNp
    _ = _ := mul_one _

/-- The alphabet size cap used in the upper construction satisfies its bit budget. -/
theorem alphabet_budget (N b h d : ℕ) :
    h * (d * (min (N^2) (1 + b / (d*h)) - 1)) ≤ b := by
  have hu : min (N^2) (1 + b / (d*h)) - 1 ≤ b / (d*h) := by
    have hb := min_le_right (N^2) (1 + b / (d*h))
    have hz : 0 ≤ b / (d*h) := Nat.zero_le _
    omega
  calc
    _ ≤ h * (d * (b / (d*h))) := Nat.mul_le_mul_left h (Nat.mul_le_mul_left d hu)
    _ = (d*h) * (b / (d*h)) := by ring
    _ ≤ _ := Nat.mul_div_le b (d*h)

/-- Global bound for the actual projected construction, with no assumptions
on the sizes of the individual groups. -/
theorem projected_relative_error_sq {β γ : Type*} [Fintype β] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {n : ℕ}
    {a : α → ℕ} (haf : AverageFree d a) (ha : ∀ z, a z ≤ M)
    (hb : h * (d * M) ≤ b) (hh : 0 < h) (hqh : q ≤ h)
    (group : β → γ) (letter : β → α)
    (hinj : Function.Injective fun t => (group t, letter t))
    (hn : Fintype.card β ≤ 2^n) (hsize : (d+1)*n ≤ h) :
    let E := fun (x : Fin d → β) (y : β) =>
      if ∀ i, group (x i) = group y then smallError (exponent a h (letter ∘ x) (letter y)) else 0
    (∑ x, ∑ y, E x y ^ 2) * (2 : ℚ)^((d+2)*n) ≤ (Fintype.card β : ℚ) := by
  apply relative_error_sq _ _ hn hsize
  intro x y
  exact (projected_blocks haf ha hb hh hqh group letter hinj x y).2.2.2

/-- The four-letter example of the note. -/
def four (i : Fin 4) : ℕ := if i.val < 2 then i.val else i.val + 1

theorem four_average_free : AverageFree 2 four := by
  intro x y he
  rw [Fin.sum_univ_two] at he
  intro i
  have him : i = 0 ∨ i = 1 := by omega
  unfold four at he
  rcases him with rfl | rfl <;> split_ifs at he <;> omega

theorem four_label_block (x : Fin 2 → Fin 4) (y : Fin 4) :
    let e := exponent four 24 x y
    (if ∀ i, x i = y then (1 : ℚ) else 0) = simple four 24 x y + largeError e + smallError e ∧
      OnGrid 192 (simple four 24 x y) ∧ Divisible 24 (largeError e) ∧
      |smallError e| ≤ ((2 : ℚ)^24)⁻¹ := by
  have hu : ∀ i, four i ≤ 4 := by
    intro i
    unfold four
    split <;> omega
  exact rank_one_block four_average_free hu (by decide) (by decide) le_rfl x y

section Sphere

variable {t B D : ℕ}

/-- Base-B encoding of a finite string, least significant digit first. -/
def pack (B : ℕ) (v : Fin t → ℕ) : ℕ := ∑ j, B ^ j.val * v j

theorem pack_succ (B : ℕ) (v : Fin (t + 1) → ℕ) :
    pack B v = v 0 + B * pack B (fun j : Fin t => v j.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp [pow_succ', mul_assoc]

theorem pack_lt {v : Fin t → ℕ} (hv : ∀ j, v j < B) :
    pack B v < B^t := by
  induction t with
  | zero => simp [pack]
  | succ n ih =>
    have h₀ := hv 0
    have h₁ := ih (v := fun j => v j.succ) (fun j => hv j.succ)
    rw [pack_succ, pow_succ']
    have hm := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h₁)
    rw [Nat.mul_succ] at hm
    omega

theorem pack_unique {u v : Fin t → ℕ}
    (hu : ∀ j, u j < B) (hv : ∀ j, v j < B)
    (he : pack B u = pack B v) : u = v := by
  induction t with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [pack_succ, pack_succ] at he
    have h₀ : u 0 = v 0 := by
      have hm := congrArg (fun z : ℕ => z % B) he
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu 0),
        Nat.mod_eq_of_lt (hv 0)] using hm
    rw [h₀] at he
    have ht : (fun j : Fin n => u j.succ) = fun j => v j.succ :=
      ih (fun j => hu j.succ) (fun j => hv j.succ)
        (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (hu 0)) (Nat.add_left_cancel he))
    funext i
    exact Fin.cases h₀ (fun j => congrFun ht j) i

/-- If the largest possible digit sum is below B, the encoded equality
is already a coordinatewise equality. -/
theorem no_carries {u : Fin d → Fin t → ℕ} {v : Fin t → ℕ}
    (hu : ∀ i j, u i j ≤ D) (hv : ∀ j, v j ≤ D) (hB : d * D < B)
    (he : (∑ i, pack B (u i)) = d * pack B v) :
    ∀ j, (∑ i, u i j) = d * v j := by
  have hleft : ∀ j, (∑ i, u i j) < B := by
    intro j
    apply lt_of_le_of_lt _ hB
    calc
      _ ≤ ∑ _ : Fin d, D := sum_le_sum fun i _ => hu i j
      _ = _ := by simp
  have hright : ∀ j, d * v j < B := fun j =>
    lt_of_le_of_lt (Nat.mul_le_mul_left d (hv j)) hB
  have hp : pack B (fun j => ∑ i, u i j) = pack B (fun j => d * v j) := by
    unfold pack at he ⊢
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact congrFun (pack_unique hleft hright hp)

/-- On a common squared-radius shell every such average is constant.
The integer sum of squared distances is zero. -/
theorem shell_rigidity {u : Fin d → Fin t → ℕ} {v : Fin t → ℕ}
    (he : ∀ j, (∑ i, u i j) = d * v j)
    (hs : ∀ i, (∑ j, u i j ^ 2) = ∑ j, v j ^ 2) : ∀ i, u i = v := by
  have he' : ∀ j, (∑ i, (u i j : ℤ)) = (d : ℤ) * v j := by
    intro j
    exact_mod_cast he j
  have hs' : ∀ i, (∑ j, (u i j : ℤ)^2) = ∑ j, (v j : ℤ)^2 := by
    intro i
    exact_mod_cast hs i
  have hcross : (∑ i, ∑ j, 2 * (u i j : ℤ) * v j) =
      2 * d * (∑ j, (v j : ℤ)^2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, ← Finset.mul_sum, he']
    ring
  have hz : (∑ i, ∑ j, ((u i j : ℤ) - v j)^2) = 0 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs']
    rw [hcross]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  intro i
  funext j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ((u i j : ℤ) - v j))).mp hz i (mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg ((u i j : ℤ) - v j))).mp hi j (mem_univ _)
  have hh := sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  exact_mod_cast hh

/-- A common squared norm converts an injective digit representation into
an average-free alphabet whenever there are no carries. -/
theorem shell_average_free (v : α → Fin t → ℕ) (hinj : Function.Injective v)
    (hv : ∀ z j, v z j ≤ D) (hB : d * D < B)
    (hs : ∀ z w, (∑ j, v z j ^ 2) = ∑ j, v w j ^ 2) :
    AverageFree d (fun z => pack B (v z)) := by
  intro x y he i
  have hc := no_carries (u := fun i => v (x i)) (v := v y)
    (fun i => hv (x i)) (hv y) hB he
  exact hinj (shell_rigidity hc (fun i => hs (x i) y) i)

end Sphere

/-- Finite pigeonhole bound, without rounding the average fiber size. -/
theorem large_fiber {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [DecidableEq κ] (f : ι → κ) :
    ∃ z, Fintype.card ι ≤ Fintype.card κ * (univ.filter (fun x => f x = z)).card := by
  let c := fun z => (univ.filter (fun x => f x = z)).card
  obtain ⟨z, _, hz⟩ := (univ : Finset κ).exists_max_image c univ_nonempty
  refine ⟨z, ?_⟩
  calc
    _ = ∑ w : κ, c w := by
      simpa [c] using (Finset.sum_card_fiberwise_eq_card_filter univ univ f).symm
    _ ≤ ∑ _ : κ, c z := Finset.sum_le_sum hz
    _ = _ := by simp [c]

/-- Finite quantitative digit-sphere construction. For d+1 sites and D positive
the usual base B = (d+1)D satisfies both hypotheses. -/
theorem large_alphabet (d t D B : ℕ) (hD : D ≤ B) (hB : d * D < B) :
    ∃ S : Finset (Fin t → Fin D),
      D^t ≤ (t * D^2 + 1) * S.card ∧
      ∃ a : S → ℕ, AverageFree d a ∧ ∀ z, a z < B^t := by
  let radius : (Fin t → Fin D) → Fin (t*D^2 + 1) := fun v =>
    ⟨∑ j, (v j).val ^ 2, by
      apply Nat.lt_succ_of_le
      calc
        _ ≤ ∑ _ : Fin t, D^2 :=
          sum_le_sum fun j _ => Nat.pow_le_pow_left (v j).isLt.le 2
        _ = _ := by simp⟩
  obtain ⟨z, hz⟩ := large_fiber radius
  let S := univ.filter fun x => radius x = z
  let v := fun (x : S) (j : Fin t) => (x.val j).val
  refine ⟨S, ?_, (fun x => pack B (v x)), ?_, ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hz
  · apply shell_average_free v _ _ hB
    · intro x y
      have hx : radius x.val = z := (mem_filter.mp x.property).2
      have hy : radius y.val = z := (mem_filter.mp y.property).2
      exact congrArg Fin.val (hx.trans hy.symm)
    · intro x y he
      exact Subtype.ext (funext fun i => Fin.ext (congrFun he i))
    · intro x j
      exact (x.val j).isLt.le
  · intro x
    exact pack_lt fun j => lt_of_lt_of_le (x.val j).isLt hD

/-- An explicit version of the logarithmic size estimate. Given a cap P,
choose s so that 2^(s²) ≤ P < 2^((s+1)²), and K with d+1 ≤ 2^K.
The alphabet loses at most (K+5)s+1 bits relative to P. -/
theorem alphabet_rate {s K P : ℕ} (hd : d + 1 ≤ 2^K)
    (hlo : 2^(s^2) ≤ P) (hhi : P < 2^((s+1)^2)) :
    ∃ (g : ℕ) (a : Fin g → ℕ), AverageFree d a ∧ (∀ z, a z < P) ∧
      P ≤ 2^((K+5)*s+1) * g := by
  by_cases hs : K ≤ s
  · let D : ℕ := 2^(s-K)
    have hD : 0 < D := by unfold D; positivity
    have hBD : 2^K * D = 2^s := by
      unfold D
      rw [← pow_add, Nat.add_sub_of_le hs]
    have hdigit : D ≤ 2^s := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hbase : d * D < 2^s := by
      rw [← hBD]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hD
    obtain ⟨S, hc, a, ha, hu⟩ := large_alphabet d s D (2^s) hdigit hbase
    let e := (Fintype.equivFin S).symm
    refine ⟨Fintype.card S, fun i => a (e i), ?_, ?_, ?_⟩
    · intro x y he i
      exact e.injective (ha (e ∘ x) (e y) he i)
    · intro z
      apply lt_of_lt_of_le (hu (e z))
      simpa only [sq, pow_mul] using hlo
    · rw [Fintype.card_coe]
      have hc' : s * D^2 + 1 ≤ 2^(3*s) := by
        calc
          _ ≤ (s+1) * D^2 := by
            have : 0 < D^2 := by positivity
            rw [add_mul, one_mul]
            omega
          _ ≤ 2^s * (2^s)^2 :=
            Nat.mul_le_mul (Nat.succ_le_of_lt s.lt_two_pow_self) (Nat.pow_le_pow_left hdigit 2)
          _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have hsquare : (2 : ℕ)^(s^2) = 2^(K*s) * D^s := by
        rw [pow_mul, ← mul_pow, hBD, ← pow_mul, sq]
      calc
        _ ≤ 2^((s+1)^2) := hhi.le
        _ = 2^(2*s+1) * 2^(s^2) := by rw [← pow_add]; congr 1; ring
        _ = 2^(2*s+1) * (2^(K*s) * D^s) := by rw [hsquare]
        _ ≤ 2^(2*s+1) * (2^(K*s) * (2^(3*s) * S.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hc')))
        _ = _ := by
          rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · refine ⟨1, fun _ => 0, ?_, ?_, ?_⟩
    · intro x y _ i
      exact Subsingleton.elim _ _
    · intro _
      exact lt_of_lt_of_le (by positivity) hlo
    · rw [mul_one]
      exact le_trans hhi.le (Nat.pow_le_pow_right (by decide)
        (by nlinarith [Nat.mul_le_mul_right s (lt_of_not_ge hs).le]))

/-- A finite existence theorem with all three resources visible.
The alphabet size, the denominator budget and the total squared error
are controlled simultaneously. Input tuples refer to a single group. -/
theorem arithmetic_construction {s K P : ℕ} (hd : d + 1 ≤ 2^K)
    (hlo : 2^(s^2) ≤ P) (hhi : P < 2^((s+1)^2))
    (hb : h * (d * (P-1)) ≤ b) (hh : 0 < h) (hqh : q ≤ h) :
    ∃ (g : ℕ) (u v : Fin g → ℚ) (G E : (Fin d → Fin g) → Fin g → ℚ),
    P ≤ 2^((K+5)*s+1) * g ∧
    (∀ (x : Fin d → Fin g) (y : Fin g),
            let z := (∏ i, u (x i)) * v y
            (if ∀ i, x i = y then (1 : ℚ) else 0) = z + G x y + E x y ∧
            OnGrid b z ∧ Divisible q (G x y) ∧ |E x y| ≤ ((2 : ℚ)^h)⁻¹) ∧
    (∑ x, ∑ y, E x y ^ 2) ≤ (g : ℚ)^(d+1) * (((2 : ℚ)^h)⁻¹)^2 := by
  obtain ⟨g, a, haf, hu, hg⟩ := alphabet_rate hd hlo hhi
  have hbound : ∀ z, a z ≤ P-1 := fun z => Nat.le_sub_one_of_lt (hu z)
  have he := rank_one_block haf hbound hb hh hqh
  refine ⟨g, fun i => (2 : ℚ)^(h * a i), fun j => ((2 : ℚ)^(h * (d * a j)))⁻¹,
    fun x y => largeError (exponent a h x y), fun x y => smallError (exponent a h x y),
    hg, ?_, ?_⟩
  · intro x y
    simpa only [simple_factorization] using he x y
  · have hsum := frobenius_sq (d := d) (h := h)
      (fun x y => smallError (exponent a h x y)) (fun x y => (he x y).2.2.2)
    simpa only [Fintype.card_fin] using hsum

end Discovery.ArithmeticBlock
