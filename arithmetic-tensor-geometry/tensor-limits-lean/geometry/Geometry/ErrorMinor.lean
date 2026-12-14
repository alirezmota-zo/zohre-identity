import Geometry.Hadamard
import Geometry.MinorDepth
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The quantitative error-minor obstruction in Corollary 6.3.
Only rows coming from the low-rank rational matrix cost denominator bits.
No denominators of a factorisation of that matrix enter the argument. -/
noncomputable section
namespace TensorLimits.ErrorMinor
open Matrix Finset Module
open scoped Classical

variable {ι κ : Type} {b M j : ℕ}

def rowRank {F : Type} [Field F] (A : Matrix ι κ F) :=
  finrank F (Submodule.span F (Set.range (fun i => A i)))

def OnGrid (b : ℕ) (Z : Matrix ι κ ℚ) :=
  ∀ i k, ∃ z : ℤ, (2:ℚ)^b * Z i k = z

def embed (A : Matrix ι κ ℤ) : Matrix ι κ ℚ := A.map (Int.castRingHom ℚ)

def mixed (A : Matrix (Fin j) (Fin j) ℤ) (Z : Matrix (Fin j) (Fin j) ℚ)
    (S : Finset (Fin j)) : Matrix (Fin j) (Fin j) ℚ :=
  Matrix.of (S.piecewise (-Z) (embed A))

lemma expand (A : Matrix (Fin j) (Fin j) ℤ) (Z : Matrix (Fin j) (Fin j) ℚ) :
    (embed A - Z).det = ∑ S : Finset (Fin j), (mixed A Z S).det := by
  rw [sub_eq_add_neg,add_comm]
  exact detRowAlternating.toMultilinearMap.map_add_univ (-Z) (embed A)

lemma card_bound (A : Matrix (Fin j) (Fin j) ℤ) (Z : Matrix (Fin j) (Fin j) ℚ)
    (S : Finset (Fin j)) (hd : (mixed A Z S).det ≠ 0) : S.card ≤ rowRank Z := by
  have hi : LinearIndependent ℚ (fun i => mixed A Z S i) :=
    by_contra fun h => hd (det_eq_zero_of_not_linearIndependent_rows h)
  have hs : LinearIndependent ℚ (fun i : S => mixed A Z S i.val) := hi.comp (fun i : S => i.val) Subtype.val_injective
  have hsub : Submodule.span ℚ (Set.range (fun i : S => mixed A Z S i.val)) ≤
      Submodule.span ℚ (Set.range (fun i => Z i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change S.piecewise (-Z) (embed A) i.val ∈ _
    simp only [Finset.piecewise,i.property,if_true]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨i.val,rfl⟩)
  have hb := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hs,Fintype.card_coe] at hb
  exact hb

lemma clear_mixed (A : Matrix (Fin j) (Fin j) ℤ) (Z : Matrix (Fin j) (Fin j) ℚ)
    (S : Finset (Fin j)) (hz : OnGrid b Z) :
    ∃ z : ℤ, (2:ℚ)^(b*S.card) * (mixed A Z S).det = z := by
  let c : Fin j → ℚ := fun i => if i ∈ S then 2^b else 1
  have hc : (∏ i, c i) = 2^(b*S.card) := by
    simp [c,pow_mul]
  have hg : ∀ i k, ∃ z : ℤ, c i * mixed A Z S i k = z := by
    intro i k
    by_cases hi : i ∈ S
    · obtain ⟨z,he⟩ := hz i k
      exact ⟨-z,by simp [c,mixed,Finset.piecewise,hi,he]⟩
    · exact ⟨A i k,by simp [c,mixed,Finset.piecewise,hi,embed]⟩
  choose z h using hg
  let D : Matrix (Fin j) (Fin j) ℤ := Matrix.of z
  refine ⟨D.det,?_⟩
  rw [← hc,← det_mul_column]
  have hm : Matrix.of (fun i k => c i * mixed A Z S i k) = embed D := by
    ext i k
    exact h i k
  rw [hm]
  exact ((Int.castRingHom ℚ).map_det D).symm

theorem clear_det (A : Matrix (Fin j) (Fin j) ℤ) (Z : Matrix (Fin j) (Fin j) ℚ)
    (hz : OnGrid b Z) (hr : rowRank Z ≤ M) :
    ∃ z : ℤ, (2:ℚ)^(b*M) * (embed A - Z).det = z := by
  have hh : ∀ S : Finset (Fin j), ∃ z : ℤ, (2:ℚ)^(b*M) * (mixed A Z S).det = z := by
    intro S
    by_cases hd : (mixed A Z S).det = 0
    · exact ⟨0,by rw [hd,mul_zero,Int.cast_zero]⟩
    obtain ⟨m,hm⟩ := clear_mixed A Z S hz
    have hle := Nat.mul_le_mul_left b ((card_bound A Z S hd).trans hr)
    refine ⟨2^(b*M-b*S.card)*m,?_⟩
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← hm,← mul_assoc,← pow_add,Nat.sub_add_cancel hle]
  choose z h using hh
  refine ⟨∑ S, z S,?_⟩
  rw [expand,Finset.mul_sum,Int.cast_sum]
  exact sum_congr rfl (fun S _ => h S)


def Small {s t : Type} (K : ℝ) (E : Matrix s t ℚ) :=
  ∀ i k, |(E i k : ℝ)| ≤ 1/K

lemma small_det (E : Matrix (Fin j) (Fin j) ℚ) {K : ℝ}
    (hk : 0 < K) (hj : (j:ℝ) ≤ K) (he : Small K E) :
    |(E.det : ℝ)| ≤ Real.sqrt (1/K)^j := by
  let R := E.map (Rat.castHom ℝ)
  have hd : (E.det : ℝ) = R.det := (Rat.castHom ℝ).map_det E
  rw [hd]
  apply LocalSelection.hadamard_rows R (Real.sqrt_nonneg _)
  intro i
  rw [Real.sq_sqrt (by positivity)]
  calc
    R i ⬝ᵥ R i ≤ ∑ _k : Fin j, (1/K)^2 := by
      apply sum_le_sum
      intro k _
      change (E i k : ℝ) * (E i k : ℝ) ≤ _
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he i k) _
    _ = j * (1/K)^2 := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ K * (1/K)^2 := mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    _ = 1/K := by field_simp

theorem det_zero_pow (A : Matrix (Fin j) (Fin j) ℤ) (Z : Matrix (Fin j) (Fin j) ℚ)
    {K : ℝ} (hk : 0 < K) (hj : (j:ℝ) ≤ K)
    (hgap : (2:ℝ)^(2*(b*M)) < K^j) (hz : OnGrid b Z) (hr : rowRank Z ≤ M)
    (he : Small K (embed A - Z)) : (embed A - Z).det = 0 := by
  let E := embed A - Z
  obtain ⟨z,hz'⟩ := clear_det A Z hz hr
  have hze : (2:ℝ)^(b*M)*(E.det : ℝ) = z := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) hz'
    simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast] at h
    exact h
  have hsmall := small_det E hk hj he
  have hlt : (2:ℝ)^(b*M) * Real.sqrt (1/K)^j < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [one_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (b*M),Nat.mul_comm j 2,
      pow_mul (Real.sqrt _),Real.sq_sqrt (by positivity),one_div,inv_pow,← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr hgap
  have ha : |(z:ℝ)| < 1 := by
    rw [← hze,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(b*M))]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsmall (by positivity)) hlt
  have hz0 : z = 0 := by
    have hh : |z| < 1 := by exact_mod_cast ha
    obtain ⟨hl,hu⟩ := abs_lt.mp hh
    omega
  rw [hz0,Int.cast_zero] at hz'
  exact (mul_eq_zero.mp hz').resolve_left (by positivity)

def lg (K : ℝ) := Real.log K / Real.log 2

theorem det_zero (A : Matrix (Fin j) (Fin j) ℤ) (Z : Matrix (Fin j) (Fin j) ℚ)
    {K : ℝ} (hk : 0 < K) (hj : (j:ℝ) ≤ K)
    (hgap : 2*(b:ℝ)*M < j * lg K) (hz : OnGrid b Z) (hr : rowRank Z ≤ M)
    (he : Small K (embed A - Z)) : (embed A - Z).det = 0 := by
  refine det_zero_pow A Z hk hj ?_ hz hr he
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  unfold lg at hgap
  rw [← mul_div_assoc] at hgap
  have hh := (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hgap
  push_cast
  linarith


end TensorLimits.ErrorMinor
