import Mathlib.Data.Set.Card
import Mathlib.Tactic.Convert
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Rational products, integral lifts and prime powers, Section 3.
The axes of a tensor power are nested products. All the error terms and
all the lifted outputs have integer entries. The decomposition uses ℚ. -/
namespace TensorLimits.Lifts
open Finset
noncomputable section
abbrev Cube (α : Type) := α → α → α → ℤ
variable {α β : Type} {w : ℤ} {r c : ℕ}

def CP (T : Cube α) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = r ∧
    ∃ (a b c : ι → α → ℚ), ∀ x y z, (T x y z : ℚ) = ∑ i, a i x * b i y * c i z

theorem cp_zero : CP (α := α) 0 0 :=
  ⟨Empty, inferInstance, by simp, 0, 0, 0, by simp⟩

theorem cp_one : CP (fun _ _ _ : α => 1) 1 :=
  ⟨Unit, inferInstance, by simp, (fun _ _ => 1), (fun _ _ => 1), (fun _ _ => 1), by simp⟩

theorem cp_slice [Fintype α] (T : Cube α) : CP T (Fintype.card α ^ 2) := by
  classical
  refine ⟨α × α, inferInstance, by simp [sq],
    (fun i x => if i.1 = x then 1 else 0), (fun i y => if i.2 = y then 1 else 0),
    (fun i z => T i.1 i.2 z), ?_⟩
  intro x y z
  simp [Fintype.sum_prod_type, ite_mul]

theorem cp_add {A B : Cube α} (ha : CP A r) (hb : CP B c) : CP (A + B) (r+c) := by
  obtain ⟨ι, fi, rfl, a, b, d, h⟩ := ha
  obtain ⟨κ, fk, rfl, a', b', d', h'⟩ := hb
  refine ⟨ι ⊕ κ, inferInstance, by simp, Sum.elim a a', Sum.elim b b', Sum.elim d d', ?_⟩
  intro x y z
  simp [h, h', Fintype.sum_sum_type]

def kron (A : Cube α) (B : Cube β) : Cube (α × β) :=
  fun x y z => A x.1 y.1 z.1 * B x.2 y.2 z.2

theorem cp_kron {A : Cube α} {B : Cube β} (ha : CP A r) (hb : CP B c) :
    CP (kron A B) (r*c) := by
  obtain ⟨ι, fi, rfl, a, b, d, h⟩ := ha
  obtain ⟨κ, fk, rfl, a', b', d', h'⟩ := hb
  refine ⟨ι × κ, inferInstance, by simp,
    (fun i x => a i.1 x.1 * a' i.2 x.2), (fun i y => b i.1 y.1 * b' i.2 y.2),
    (fun i z => d i.1 z.1 * d' i.2 z.2), ?_⟩
  intro x y z
  simp only [kron, Int.cast_mul, h, h', Fintype.sum_prod_type, sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def Axis (α : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => α × Axis α n

def power (S : Cube α) : (n : ℕ) → Cube (Axis α n)
  | 0 => fun _ _ _ => 1
  | n+1 => kron S (power S n)

def Cong (w : ℤ) (S A : Cube α) := ∀ x y z, w ∣ S x y z - A x y z

def trunc (S A : Cube α) : (v q : ℕ) → Cube (Axis α v)
  | _, 0 => 0
  | 0, _+1 => fun _ _ _ => 1
  | v+1, q+1 => kron A (trunc S A v (q+1)) + kron (S-A) (trunc S A v q)

def cost (r c : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _+1 => 1
  | v+1, q+1 => r * cost r c v (q+1) + c * cost r c v q

variable {S A : Cube α}

theorem trunc_mod (ha : Cong w S A) (v q : ℕ) :
    Cong (w^q) (power S v) (trunc S A v q) := by
  induction v generalizing q with
  | zero => cases q <;> simp [Cong, trunc, power]
  | succ v ih =>
    cases q with
    | zero => simp [Cong]
    | succ q =>
      intro x y z
      change α × Axis α v at x y z
      have h1 := dvd_mul_of_dvd_right (ih (q+1) x.2 y.2 z.2) (A x.1 y.1 z.1)
      have h2 := mul_dvd_mul (ha x.1 y.1 z.1) (ih q x.2 y.2 z.2)
      rw [← pow_succ'] at h2
      convert dvd_add h1 h2 using 1
      simp only [trunc, power, kron, Pi.add_apply, Pi.sub_apply]
      ring

theorem trunc_cp (ha : CP A r) (hc : CP (S-A) c) (v q : ℕ) :
    CP (trunc S A v q) (cost r c v q) := by
  induction v generalizing q with
  | zero => cases q <;> simp only [trunc, cost]; exact cp_zero; exact cp_one
  | succ v ih =>
    cases q with
    | zero => rw [trunc, cost]; exact cp_zero
    | succ q =>
      rw [trunc, cost]
      exact cp_add (cp_kron ha (ih (q+1))) (cp_kron hc (ih q))

private def term (r c v i : ℕ) := v.choose i * r^(v-i) * c^i

private theorem split_term (v i : ℕ) :
    term r c (v+1) (i+1) = r * term r c v (i+1) + c * term r c v i := by
  simp only [term, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, pow_succ c]
  by_cases h : i < v
  · rw [show v - i = v - (i+1) + 1 by omega, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : v < i+1)]
    ring

theorem cost_formula (v q : ℕ) :
    cost r c v q = ∑ i ∈ range q, v.choose i * r^(v-i) * c^i := by
  change cost r c v q = ∑ i ∈ range q, term r c v i
  induction v generalizing q with
  | zero =>
    cases q with
    | zero => simp [cost]
    | succ q => simp [cost, sum_range_succ', term]
  | succ v ih =>
    cases q with
    | zero => simp [cost]
    | succ q =>
      rw [cost, ih, ih, sum_range_succ', sum_range_succ']
      simp only [split_term, sum_add_distrib, mul_add, mul_sum]
      have h : term r c (v+1) 0 = r * term r c v 0 := by simp [term, pow_succ']
      rw [h]
      ring

/-- Equation (3.1). Choosing S to be the j-th power gives c = d^(2j). -/
theorem integral_lift [Fintype α] (ha : Cong w S A) (hr : CP A r) (v q : ℕ) :
    ∃ B, Cong (w^q) (power S v) B ∧
      CP B (∑ i ∈ range q, v.choose i * r^(v-i) * (Fintype.card α ^ 2)^i) := by
  rw [← cost_formula]
  exact ⟨_, trunc_mod ha v q, trunc_cp hr (cp_slice _) v q⟩

end
end TensorLimits.Lifts
