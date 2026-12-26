import RadixSubset

/-! Finite covering by twelve additive addresses.
The same addresses work for every assignment of integer targets.
All choices have the common address range [0,R), allowing unused slots. -/
noncomputable section
namespace Twelve
open Finset
open Descending

variable {I S Z : Type} [Fintype I] [Fintype S] [Fintype Z] [DecidableEq Z]

structure Address (x : I → S → Z) (R f : ℕ) where
  A : S → Z → ℤ
  C : Finset S
  a : I → ℕ
  marked : ℕ → Prop
  add : ∀ i, ∑ s, A s (x i s) = (a i : ℤ)
  range : ∀ i, a i < R
  rank : ∀ m < R, marked m →
    (incidence (fun i (s : C) => x i s.val) a m).rank = Fintype.card {i : I // a i = m}
  gap : ∀ i, ¬ marked (a i) →
    ∃ L : ℕ, (C.card : ℤ) ≤ ((2 : ℤ)^f)^L ∧
      ∀ j, a i < j → j < R → marked j → a i + L < j

variable {x : I → S → Z} {R f : ℕ}

def Address.hits (d : Address x R f) (i : I) : Prop := d.marked (d.a i)

def Reads (x : I → S → Z) (w : ℤ) (K : ℝ) (b : ℕ) (T : I → ℤ) : Prop :=
  ∃ (u : Fin 12 → S → Z → ℚ) (g y : I → ℤ), ∀ i,
    let z := ∑ l : Fin 12, ∏ s, u l s (x i s)
    (2 : ℚ)^b * z = y i ∧ |(T i : ℝ) - ((z : ℝ) + (w : ℝ) * g i)| < K⁻¹

omit [Fintype I] [Fintype Z] [DecidableEq Z] in
theorem combine (x : I → S → Z) (u : Fin 12 → S → Z → ℚ)
    (g y t : Fin 12 → I → ℤ) (T : I → ℤ) (w : ℤ) (K : ℝ) (b : ℕ)
    (hK : 0 < K) (ht : ∀ i, ∑ l, t l i = T i)
    (h : ∀ l i, (2:ℚ)^b * (∏ s, u l s (x i s)) = y l i ∧
      |(t l i:ℝ) - ((↑(∏ s, u l s (x i s)) : ℝ) + (w:ℝ)*g l i)| < (12*K)⁻¹) :
    Reads x w K b T := by
  refine ⟨u,fun i => ∑ l, g l i, fun i => ∑ l, y l i, ?_⟩
  intro i
  dsimp only
  constructor
  · rw [mul_sum, Int.cast_sum]
    exact sum_congr rfl fun l _ => (h l i).1
  · rw [← ht i, Int.cast_sum, Rat.cast_sum, Int.cast_sum, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    apply lt_of_lt_of_eq (sum_lt_sum_of_nonempty univ_nonempty (fun l _ => (h l i).2))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

/-- Every target is assigned once and all twelve products are solved on
their entire marked fibres. A position outside the owner's fibres is
impossible by the coverage hypothesis. -/
theorem from_addresses [Nonempty S] (d : Fin 12 → Address x R f)
    (cover : ∀ i, ∃ l, (d l).hits i)
    (w : ℤ) (hw : 0 < w) {K : ℝ} (hK : 0 < K) (hf : 48 * (w:ℝ) * K ≤ 2^f) :
    ∀ T : I → ℤ, Reads x w K (2*R*f) T := by
  classical
  choose owner owns using cover
  intro T
  let t := fun l i => if l = owner i then T i else 0
  have ht (i) : ∑ l, t l i = T i := by simp [t]
  have hz (l i) (hi : ¬(d l).marked ((d l).a i)) : t l i = 0 := by
    have ne : l ≠ owner i := by
      intro e
      subst l
      exact hi (owns i)
    simp [t, ne]
  have hs (l : Fin 12) := selected_interpolation x (d l).A (d l).C (d l).a R f
    (t l) w hw (show 0 < 12*K by positivity) (by linarith)
    (d l).add (d l).range (d l).marked (fun m hm => (d l).rank m hm)
    (fun i hi => ⟨hz l i hi, (d l).gap i hi⟩)
  choose u hu using hs
  choose y g h using hu
  exact combine x u g y t T w K _ hK ht h

omit [Fintype I] [Fintype S] [Fintype Z] [DecidableEq Z] in
theorem precision {k P R f : ℕ} {H : ℝ}
    (hk : 0 < k) (hr : k * R ≤ 2048 * P) (hf : (f:ℝ) ≤ 3*H) :
    ((2*R*f:ℕ):ℝ) ≤ 12288 * H * P / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hr' : (k:ℝ)*R ≤ 2048*P := by exact_mod_cast hr
  apply (le_div_iff₀ hk').mpr
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hr' (show (0:ℝ) ≤ f by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hf (show (0:ℝ) ≤ P by positivity)
  linarith

#print axioms combine
#print axioms from_addresses
#print axioms precision
end Twelve
end
