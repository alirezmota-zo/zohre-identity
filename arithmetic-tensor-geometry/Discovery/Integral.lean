import Discovery.Wireless
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact lower bound with no denominator bits, for the rational wireless model. -/
namespace Discovery.Integral
open Discovery.ArithmeticBlock Discovery.Alphabet

private theorem integral_entry {q h : ℕ} (hq : 1 ≤ q) (hh : q ≤ h)
    (a : ℤ) (z g e : ℚ) (heq : (a:ℚ) = z + g + e)
    (hz : OnGrid 0 z) (hg : Divisible q g) (he : |e| ≤ ((2:ℚ)^h)⁻¹) :
    ∃ t : ℤ, z = (t:ℚ) ∧ (t:ZMod 2) = (a:ZMod 2) := by
  obtain ⟨t,ht⟩ := hz
  simp only [pow_zero,one_mul] at ht
  obtain ⟨w,hw⟩ := hg
  have hsmall : |e| < 1 := lt_of_le_of_lt he
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega)))
  have hi : ((a - t - 2^q*w : ℤ) : ℚ) = e := by
    push_cast
    rw [ht, hw] at heq
    linarith
  rw [← hi] at hsmall
  have hzero : |a - t - 2^q*w| < (1:ℤ) := by exact_mod_cast hsmall
  have hz0 : a - t - 2^q*w = 0 := by
    rw [abs_lt] at hzero
    omega
  have hmod := congrArg (fun i : ℤ => (i : ZMod 2)) hz0
  have htwo : (2:ZMod 2) = 0 := by decide
  push_cast at hmod
  rw [htwo,zero_pow (by omega : q ≠ 0), zero_mul, sub_zero] at hmod
  exact ⟨t,ht,(sub_eq_zero.mp hmod).symm⟩

theorem integral_wireless {n d M q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (h : Wireless n d M 0 q) : 2^n ≤ M := by
  obtain ⟨u,v,G,E,hpoint,_⟩ := h
  let A : Matrix (Fin (2^n)) (Fin M) ℚ := Matrix.of fun i t => ∏ _ : Fin d, u t i
  let B : Matrix (Fin M) (Fin (2^n)) ℚ := Matrix.of v
  have hw (i j : Fin (2^n)) :
      ∃ t : ℤ, (A*B) i j = t ∧ (t:ZMod 2) = if i = j then 1 else 0 := by
    have hxy := hpoint (fun _ => i) j
    dsimp only at hxy
    have htest : (∀ _ : Fin d, i = j) ↔ i = j :=
      ⟨fun H => H ⟨0, hd⟩, fun h' _ => h'⟩
    simp only [htest] at hxy
    obtain ⟨heq,hz,hg,he⟩ := hxy
    have heq' : ((if i=j then 1 else 0 : ℤ) : ℚ) =
        (A*B) i j + G (fun _ => i) j + E (fun _ => i) j := by
      simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero, Matrix.mul_apply,
        Matrix.of_apply, A, B] using heq
    obtain ⟨t,ht,ht'⟩ := integral_entry hq (by omega : q ≤ q+(d+1)*n)
      _ _ _ _ heq' hz hg he
    exact ⟨t, ht, by simpa using ht'⟩
  choose f hf hm using hw
  let C : Matrix (Fin (2^n)) (Fin (2^n)) ℤ := Matrix.of f
  have hC : C.map (fun i => (i:ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hm i j
  have hdet : C.det ≠ 0 := by
    have ht : (C.det : ZMod 2) = 1 := by rw [Int.cast_det, hC, Matrix.det_one]
    intro h0
    rw [h0, Int.cast_zero] at ht
    exact zero_ne_one ht
  have hQ : A*B = C.map (fun i => (i:ℚ)) := by
    ext i j
    exact hf i j
  have hunit : IsUnit (A*B).det := by
    rw [hQ, ← Int.cast_det, isUnit_iff_ne_zero]
    exact_mod_cast hdet
  apply (rankCondition_iff_matrix (R := ℚ)).mp inferInstance M (2^n)
    (B * (A*B)⁻¹) A
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ hunit

/-- Allocate one separate product to each label and leave surplus products
zero. This construction has both errors identically zero. -/
theorem exact_wireless {n d M q : ℕ} (hM : 2^n ≤ M) :
    Wireless n d M 0 q := by
  let f : Fin (2^n) → Fin M := Fin.castLE hM
  have hf : Function.Injective f := Fin.castLE_injective hM
  let u := fun (t : Fin M) (i : Fin (2^n)) => if f i = t then (1:ℚ) else 0
  refine ⟨u,u, fun _ _ => 0, fun _ _ => 0, ?_, ?_⟩
  · intro x y
    dsimp only
    have hz : (∑ t, (∏ i, u t (x i)) * u t y) =
        if ∀ i, x i = y then (1:ℚ) else 0 := by
      unfold u
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_ite_eq, Finset.prod_ite_zero]
      simp [hf.eq_iff]
    rw [hz]
    refine ⟨by simp, ?_, ⟨0, by simp⟩, by simp⟩
    exact ⟨if ∀ i, x i = y then 1 else 0, by simp⟩
  · simp

/-- The integral rational wireless model has an exact threshold for
every finite input size and every positive modulus exponent. -/
theorem integral_wireless_iff {n d M q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    Wireless n d M 0 q ↔ 2^n ≤ M :=
  ⟨integral_wireless hd hq, exact_wireless⟩

end Discovery.Integral
