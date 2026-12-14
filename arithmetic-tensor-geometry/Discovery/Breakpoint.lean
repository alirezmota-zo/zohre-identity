import Discovery.Integral

/-!
# An exact finite threshold in the pointwise error model

The pointwise tolerance here is stronger than the general relative norm
hypothesis in the network cost theorem. Keep that distinction when applying
the matrix equivalence.
-/

namespace Discovery.Breakpoint
open Alphabet Rate ArithmeticBlock Integral Finset

theorem two_letters (d : ℕ) : AverageFree d (fun z : Fin 2 => z.val) := by
  intro x y he i
  dsimp only at he
  apply Fin.ext
  by_contra h
  by_cases hy : y.val = 0
  · have ht : 0 < ∑ j, (x j).val :=
      sum_pos' (fun j _ => Nat.zero_le _) ⟨i,mem_univ _,by omega⟩
    rw [he, hy, mul_zero] at ht
    omega
  · have ht : (∑ j, (x j).val) < ∑ _j : Fin d, 1 :=
      sum_lt_sum (fun j _ => by have := (x j).isLt; omega)
        ⟨i,mem_univ _,by omega⟩
    have h1 : y.val = 1 := by omega
    simp [he, h1] at ht

theorem pairs {n k b q M : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hm : 2^n ≤ M*2) (hb : (k-1)*(q+k*n) ≤ b) :
    Wireless n (k-1) M b q := by
  apply wireless_of_capacity hk hq (two_letters (k-1)) _ hm
  intro z
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < ((k:ℝ)-1)*(q+(k:ℝ)*n) := mul_pos (by linarith) (by positivity)
  have hb' : ((k:ℝ)-1)*(q+(k:ℝ)*n) ≤ (b:ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hb
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k)] at h
    push_cast at h
    exact h
  have hf : 1 ≤ ⌊(b:ℝ) / (((k:ℝ)-1)*(q+(k:ℝ)*n))⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div hp).mpr hb')
  have ht : 2 ≤ 2^(2*n) := by
    exact le_trans (by decide : (2:ℕ) ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold alphabet
  exact lt_min (z.isLt.trans_le ht) (z.isLt.trans_le (by omega))

private theorem integer_if_tight {b h q : ℕ} (hb : b < h)
    (a : ℤ) (Z G E : ℚ) (he : (a:ℚ) = Z + G + E)
    (hz : OnGrid b Z) (hg : Divisible q G) (herr : |E| ≤ ((2:ℚ)^h)⁻¹) : OnGrid 0 Z := by
  obtain ⟨t,ht⟩ := hz
  obtain ⟨w,hw⟩ := hg
  let j := a - 2^q*w
  have he' : (j:ℚ) = Z + E := by
    unfold j
    push_cast
    linarith
  let u := 2^b*j-t
  have hu : (u:ℚ) = (2:ℚ)^b * E := by
    unfold u
    push_cast
    rw [he', mul_add, ht]
    ring
  have hbound : |(u:ℚ)| < 1 := by
    rw [hu, abs_mul, abs_of_pos (by positivity : (0:ℚ)<2^b)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left herr (by positivity))
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) hb
  have hint : |u| < (1:ℤ) := by exact_mod_cast hbound
  rw [abs_lt] at hint
  have hu0 : u = 0 := by omega
  have hE : E = 0 := by
    rw [hu0, Int.cast_zero] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left (by positivity)
  refine ⟨j,?_⟩
  simp [he',hE]

theorem below {n d M b q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hb : b < q+(d+1)*n) (h : Wireless n d M b q) : 2^n ≤ M := by
  obtain ⟨u,v,G,E,hpt,hsq⟩ := h
  apply integral_wireless (n := n) hd hq
  refine ⟨u,v,G,E,?_,hsq⟩
  intro x y
  obtain ⟨he,hz,hg,herr⟩ := hpt x y
  refine ⟨he, ?_, hg, herr⟩
  exact integer_if_tight hb (if ∀ i, x i = y then 1 else 0) _ _ _
    (by push_cast; exact he) hz hg herr

/-- With two sites and half to just under all of the available products,
the first admissible denominator exponent is exactly q+2n. -/
theorem matrix_iff {n M b q : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    (hm : 2^n ≤ M*2) (hlt : M < 2^n) :
    Wireless n 1 M b q ↔ q+2*n ≤ b := by
  constructor
  · intro h
    by_contra! hb
    exact (not_lt_of_ge (below (by decide : 1 ≤ 1) hq hb h)) hlt
  · intro hb
    exact pairs (k := 2) hn (by decide) hq hm (by simpa using hb)

end Discovery.Breakpoint
