import Geometry.ErrorMinorRank

/-! The rank step of Corollary 6.3 on a rectangular flattening. The
argument works over every field in which the modulus vanishes, including
characteristics dividing the output denominator. -/
noncomputable section
namespace TensorLimits.ErrorMinor
open Matrix Finset Module
open scoped Classical

variable {ι κ : Type} {b M j : ℕ} {K U : ℝ} {w : ℤ}
variable [Fintype ι] [Fintype κ]

lemma lg_pos (hk : 1 < K) : 0 < lg K :=
  div_pos (Real.log_pos hk) (Real.log_pos (by norm_num))

/-- Every rank witness at a forbidden order contradicts the determinant gap. -/
theorem error_rank_lt (A : Matrix ι κ ℤ) (Z : Matrix ι κ ℚ)
    (hk : 0 < K) (hj : (j:ℝ) ≤ K)
    (hgap : 2*(b:ℝ)*M < j * lg K) (hz : OnGrid b Z) (hr : rowRank Z ≤ M)
    (he : Small K (embed A - Z)) : rowRank (embed A - Z) < j := by
  by_contra! h
  obtain ⟨f,g,hne⟩ := rank_minor (embed A - Z) h
  exact hne (det_zero (A.submatrix f g) (Z.submatrix f g) hk hj hgap
    (fun i k => hz (f i) (g k)) ((submatrix_rank Z f g).trans hr)
    (fun i k => he (f i) (g k)))

def allowance (b M : ℕ) (K : ℝ) : ℕ := ⌊2*(b:ℝ)*M / lg K⌋₊

theorem error_rank (A : Matrix ι κ ℤ) (Z : Matrix ι κ ℚ) (hk : 1 < K)
    (hj : (allowance b M K : ℝ) + 1 ≤ K) (hz : OnGrid b Z) (hr : rowRank Z ≤ M)
    (he : Small K (embed A - Z)) : rowRank (embed A - Z) ≤ allowance b M K := by
  apply Nat.le_of_lt_succ
  apply error_rank_lt A Z (by linarith : 0 < K) _ _ hz hr he
  · simpa only [Nat.cast_succ] using hj
  · rw [Nat.cast_succ]
    exact (div_lt_iff₀ (lg_pos hk)).mp (Nat.lt_floor_add_one _)

omit [Fintype ι] [Fintype κ] in
/-- A finer tolerance than one grid step forces every error to vanish. -/
theorem exact_lift (A : Matrix ι κ ℤ) (Z : Matrix ι κ ℚ) (hk : 1 < K)
    (hb : (b:ℝ) < lg K) (hz : OnGrid b Z) (he : Small K (embed A - Z)) :
    embed A = Z := by
  have hp : 0 < K := by linarith
  have hpw : (2:ℝ)^b < K := by
    apply (Real.log_lt_log_iff (by positivity) hp).mp
    rw [Real.log_pow]
    exact (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hb
  ext i k
  obtain ⟨z,hz⟩ := hz i k
  let d := (2:ℤ)^b * A i k - z
  have hd : (d:ℚ) = (2:ℚ)^b * (embed A - Z) i k := by
    simp only [d,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Matrix.sub_apply,
      embed,map_apply,Int.coe_castRingHom,mul_sub,hz]
  have hdr : (d:ℝ) = (2:ℝ)^b * ((embed A - Z) i k : ℝ) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) hd
    simpa only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using h
  have ha : |(d:ℝ)| < 1 := by
    rw [hdr,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^b)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (he i k) (by positivity))
    rw [← mul_div_assoc,mul_one]
    exact (div_lt_one hp).mpr hpw
  have hz0 : d = 0 := by
    have hh : |d| < 1 := by exact_mod_cast ha
    obtain ⟨hl,hu⟩ := abs_lt.mp hh
    omega
  rw [hz0,Int.cast_zero] at hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left (by positivity))

def Read (T g : Matrix ι κ ℤ) (w : ℤ) (K : ℝ) (Z : Matrix ι κ ℚ) :=
  ∀ i k, |(T i k : ℝ) - (Z i k : ℝ) - (w:ℝ) * g i k| ≤ 1/K

def liftTable (T g : Matrix ι κ ℤ) (w : ℤ) :=
  Matrix.of (fun i k => T i k - w * g i k)

omit [Fintype ι] [Fintype κ] in
lemma Read.small {T g : Matrix ι κ ℤ} {Z : Matrix ι κ ℚ} (h : Read T g w K Z) :
    Small K (embed (liftTable T g w) - Z) := by
  intro i k
  simpa only [Matrix.sub_apply,embed,map_apply,Int.coe_castRingHom,liftTable,of_apply,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_intCast,Int.cast_sub,Int.cast_mul,sub_right_comm] using h i k

variable {F : Type} [Field F]

lemma rank_lift (T g : Matrix ι κ ℤ) (hw : (w:F) = 0) :
    rowRank (T.map (Int.castRingHom F)) ≤ rowRank (embed (liftTable T g w)) := by
  have hm : T.map (Int.castRingHom F) = (liftTable T g w).map (Int.castRingHom F) := by
    ext i k
    simp [liftTable,hw]
  rw [hm]
  exact reduction _

/-- The sharp integer form of the reduction step before a common budget is imposed. -/
theorem cut_rank (T g : Matrix ι κ ℤ) (Z : Matrix ι κ ℚ) (hw : (w:F) = 0)
    (hk : 1 < K) (hj : (allowance b M K : ℝ) + 1 ≤ K)
    (hz : OnGrid b Z) (hr : rowRank Z ≤ M) (he : Read T g w K Z) :
    rowRank (T.map (Int.castRingHom F)) ≤ M + allowance b M K := by
  have h := error_rank _ Z hk hj hz hr he.small
  have hu := (rank_add Z (embed (liftTable T g w) - Z)).trans (Nat.add_le_add hr h)
  rw [add_sub_cancel] at hu
  exact (rank_lift T g hw).trans hu

/-- With b below the accuracy exponent the cut has rank at most M. -/
theorem cut_rank_exact (T g : Matrix ι κ ℤ) (Z : Matrix ι κ ℚ) (hw : (w:F) = 0)
    (hk : 1 < K) (hb : (b:ℝ) < lg K)
    (hz : OnGrid b Z) (hr : rowRank Z ≤ M) (he : Read T g w K Z) :
    rowRank (T.map (Int.castRingHom F)) ≤ M := by
  apply (rank_lift T g hw).trans
  rw [exact_lift _ Z hk hb hz he.small]
  exact hr

/-- The common-budget cut estimate in Corollary 6.3.
The budget is expressed in units of log₂ K. -/
theorem corollary_6_3_cut (T g : Matrix ι κ ℤ) (Z : Matrix ι κ ℚ) (hw : (w:F) = 0)
    (hk : 1 < K) (hU : 2 + 2*U ≤ K) (hc : (M:ℝ)*(1 + (b:ℝ)/lg K) ≤ U)
    (hz : OnGrid b Z) (hr : rowRank Z ≤ M) (he : Read T g w K Z) :
    (rowRank (T.map (Int.castRingHom F)) : ℝ) ≤ 2*U := by
  have hp := lg_pos hk
  have hfloor : (allowance b M K:ℝ) ≤ 2*(b:ℝ)*M / lg K := Nat.floor_le (by positivity)
  have hsize : (M:ℝ) + allowance b M K ≤ 2*U := by
    have hmul : 2*(b:ℝ)*M / lg K = 2*M*((b:ℝ)/lg K) := by ring
    rw [hmul] at hfloor
    linarith [Nat.cast_nonneg (α:=ℝ) M]
  have hj : (allowance b M K:ℝ)+1 ≤ K := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have h := cut_rank T g Z hw hk hj hz hr he
  exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_add]; exact hsize)

end TensorLimits.ErrorMinor
