import Capacity.CapacityBound
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Shattering by tensors of bounded complex border rank

A table at each of k sites provides N parameters. We identify these kN
parameters with the variables of a monomial map. The description by a
closure of sums of products is proved equal to the polynomial description,
so no polynomial assumptions are required of the tensor statements.
-/

namespace Capacity
open Finset MvPolynomial
noncomputable section

variable {k N D v : ℕ}

/-- The rows of idx list the coordinates in any prescribed order. For an
enumeration of the full tensor, this is the usual complex border-rank set. -/
def tensorBorder (idx : Fin D → Fin k → Fin N) (M : ℕ) : Set (Fin D → ℂ) :=
  closure (Set.range (fun u : Fin M → Fin k → Fin N → ℂ =>
    fun i : Fin D => ∑ j, ∏ l, u j l (idx i l)))

/-- One grid output of bounded complex border rank reads the requested
bits. The modulus, precision, and number of terms may vary across targets. -/
def TensorReads (idx : Fin D → Fin k → Fin N) (f : Fin v → Fin D)
    (z : Fin v → Bool) (both : Bool) (B : ℝ) : Prop :=
  ∃ (M b q w : ℕ) (K : ℝ) (Z : Fin D → ℝ) (g : Fin v → ℤ),
    1 ≤ M ∧ 1 ≤ q ∧ 2^q ≤ w ∧ 2^8 ≤ K ∧
    (M:ℝ)*(1+(b:ℝ)/scale both q K) ≤ B ∧
    (fun i => (Z i : ℂ)) ∈ tensorBorder idx M ∧
    (∀ i, ∃ n : ℤ, (2:ℝ)^b * Z i = n) ∧
    (∀ i, |bit z i - (Z (f i) + (w:ℝ) * (g i : ℝ))| ≤ K⁻¹)

/-- The coordinate of a pure tensor is a monomial in the table entries. -/
def tensorMap (idx : Fin D → Fin k → Fin N) (i : Fin D) : MvPolynomial (Fin (k*N)) ℤ :=
  ∏ l : Fin k, X (finProdFinEquiv (l, idx i l))

theorem tensor_degree (idx : Fin D → Fin k → Fin N) (i : Fin D) :
    (tensorMap idx i).totalDegree ≤ k := by
  unfold tensorMap
  refine (totalDegree_finset_prod _ _).trans ?_
  simp [totalDegree_X]

theorem tensor_norm (idx : Fin D → Fin k → Fin N) (i : Fin D) :
    (∑ u ∈ (tensorMap idx i).support, ((tensorMap idx i).coeff u).natAbs) = 1 := by
  have h : tensorMap idx i =
      monomial (∑ l : Fin k, Finsupp.single (finProdFinEquiv (l, idx i l)) (1 : ℕ)) 1 := by
    rw [monomial_sum_one]
    rfl
  simp [h, support_monomial, coeff_monomial]

/-- Flattening the pair of indices (site, label) into one integer gives
the same set before closure, hence also after closure. -/
theorem tensor_border_eq (idx : Fin D → Fin k → Fin N) (M : ℕ) :
    tensorBorder idx M = border (tensorMap idx) M := by
  unfold tensorBorder border
  apply congrArg closure
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    refine ⟨fun j t => u j (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, ?_⟩
    funext i
    simp only [sum_apply, value, tensorMap, map_prod, eval₂Hom_X', Equiv.symm_apply_apply]
  · rintro _ ⟨u, rfl⟩
    refine ⟨fun j l x => u j (finProdFinEquiv (l,x)), ?_⟩
    funext i
    simp only [sum_apply, value, tensorMap, map_prod, eval₂Hom_X']

theorem tensor_reads_iff (idx : Fin D → Fin k → Fin N) (f : Fin v → Fin D)
    (z : Fin v → Bool) (both : Bool) (B : ℝ) :
    TensorReads idx f z both B ↔ Reads (tensorMap idx) f z both B := by
  simp only [TensorReads, Reads, tensor_border_eq]

/-- Uniform upper bound for both budget conventions on any ordered
subset of the N^k tensor coordinates. -/
theorem tensor_shattering_bound (idx : Fin (N^k) → Fin k → Fin N)
    (hk : 2 ≤ k) (hN : 2 ≤ N) (f : Fin v ↪ Fin (N^k))
    (both : Bool) (B : ℝ) (hB : 1 ≤ B)
    (hsh : ∀ z, TensorReads idx f z both B) :
    (v:ℝ) ≤ (if both then 1024 else 256 : ℝ)*k*N*Nat.clog 2 (k+1)*B := by
  have hp : 2 ≤ k*N :=
    le_trans (by decide : 2 ≤ 2*2) (Nat.mul_le_mul hk hN)
  have hD : N^k ≤ 2^(k*N) := by
    rw [Nat.mul_comm k N, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
  have hn (i : Fin (N^k)) :
      (∑ u ∈ (tensorMap idx i).support, ((tensorMap idx i).coeff u).natAbs) ≤ 2^(k*N) := by
    rw [tensor_norm]
    exact Nat.one_le_pow _ _ (by decide)
  have hb := shattering_bound (tensorMap idx) (tensor_degree idx) hn hp (by omega) hD
    f both B hB (fun z => (tensor_reads_iff idx f z both B).mp (hsh z))
  simpa only [Nat.cast_mul, mul_assoc] using hb

/-- Tolerance-only budget. -/
theorem tensor_tolerance_bound (idx : Fin (N^k) → Fin k → Fin N)
    (hk : 2 ≤ k) (hN : 2 ≤ N) (f : Fin v ↪ Fin (N^k))
    (B : ℝ) (hB : 1 ≤ B) (hsh : ∀ z, TensorReads idx f z false B) :
    (v:ℝ) ≤ 256*k*N*Nat.clog 2 (k+1)*B := by
  exact tensor_shattering_bound idx hk hN f false B hB hsh

/-- Combined modulus and tolerance budget. -/
theorem tensor_combined_bound (idx : Fin (N^k) → Fin k → Fin N)
    (hk : 2 ≤ k) (hN : 2 ≤ N) (f : Fin v ↪ Fin (N^k))
    (B : ℝ) (hB : 1 ≤ B) (hsh : ∀ z, TensorReads idx f z true B) :
    (v:ℝ) ≤ 1024*k*N*Nat.clog 2 (k+1)*B := by
  exact tensor_shattering_bound idx hk hN f true B hB hsh


/-- The paper's budget has no auxiliary dyadic exponent. Modulus and
accuracy may be chosen independently for each labelling. -/
def DecoupledReads (idx : Fin D → Fin k → Fin N) (f : Fin v → Fin D)
    (z : Fin v → Bool) (B : ℝ) : Prop :=
  ∃ (M b w : ℕ) (K : ℝ) (Z : Fin D → ℝ) (g : Fin v → ℤ),
    1 ≤ M ∧ 2 ≤ w ∧ 2^8 ≤ K ∧
    (M:ℝ)*(1+(b:ℝ)/max (Real.log w / Real.log 2) (Real.log K / Real.log 2)) ≤ B ∧
    (fun i => (Z i : ℂ)) ∈ tensorBorder idx M ∧
    (∀ i, ∃ u : ℤ, (2:ℝ)^b * Z i = u) ∧
    (∀ i, |bit z i - (Z (f i) + (w:ℝ) * (g i : ℝ))| ≤ K⁻¹)

/-- Rounding down the modulus exponent loses at most one. The internal
scale is at least 16, so the resulting budget increases by at most 17/16. -/
private theorem decoupled_to_combined {idx : Fin D → Fin k → Fin N} {f : Fin v → Fin D}
    {z : Fin v → Bool} {B : ℝ} (h : DecoupledReads idx f z B) :
    TensorReads idx f z true (17/16 * B) := by
  obtain ⟨M,b,w,K,Z,g,hM,hw,hK,hbudget,hborder,hgrid,herr⟩ := h
  let q := Nat.log 2 w
  have hq : 1 ≤ q := Nat.le_log_of_pow_le (by decide) (by simpa using hw)
  have hqle : 2^q ≤ w := Nat.pow_log_le_self 2 (by omega)
  refine ⟨M,b,q,w,K,Z,g,hM,hq,hqle,hK,?_,hborder,hgrid,herr⟩
  let S := scale true q K
  let H := max (Real.log w / Real.log 2) (Real.log K / Real.log 2)
  have ht := log_lower hK
  have hqS : (q:ℝ) ≤ S := le_max_left _ _
  have htS : 2*(Real.log K / Real.log 2) ≤ S := le_max_right _ _
  have hS : 0 < S := by linarith
  have hH : 0 < H := lt_of_lt_of_le (by linarith : 0 < Real.log K / Real.log 2)
    (le_max_right _ _)
  have hHS : H ≤ 17/16*S := by
    have hup : (w:ℝ) < 2^(q+1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w)
    have hlog := Real.log_le_log (by positivity) hup.le
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    have hwq := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hlog
    exact max_le (by linarith) (by linarith)
  have hcost : (b:ℝ)/S ≤ 17/16*((b:ℝ)/H) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hHS (Nat.cast_nonneg (α := ℝ) b)]
  calc
    _ ≤ M * (17/16 * (1+(b:ℝ)/H)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcost]) (Nat.cast_nonneg M)
    _ = 17/16 * (M * (1+(b:ℝ)/H)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by norm_num)

/-- Theorem 1.1, upper estimate for all integer moduli w ≥ 2 and K ≥ 256.
The cardinality bound v ≤ N^k also follows directly from the embedding f. -/
theorem decoupled_shattering_bound (idx : Fin (N^k) → Fin k → Fin N)
    (hk : 2 ≤ k) (hN : 2 ≤ N) (f : Fin v ↪ Fin (N^k))
    (B : ℝ) (hB : 1 ≤ B) (hsh : ∀ z, DecoupledReads idx f z B) :
    (v:ℝ) ≤ 1088*k*N*Nat.clog 2 (k+1)*B := by
  have h := tensor_combined_bound idx hk hN f (17/16 * B) (by linarith)
    (fun z => decoupled_to_combined (hsh z))
  convert h using 1
  ring

variable {n : ℕ}

/-- In the canonical model the smallest possible h is kn+1. If this can
fall below sixteen, the ambient dimension itself gives the bound. -/
theorem short_tensor_bound (hk : 2 ≤ k) (hn : 1 ≤ n) (h : k*n ≤ 14) :
    (2^n)^k ≤ 256*k*2^n*Nat.clog 2 (k+1) := by
  have hsub : n ≤ k*n := le_mul_of_one_le_left (by omega) (by omega)
  have hpow : 2^(k*n-n) ≤ 256*k*Nat.clog 2 (k+1) := by
    by_cases hk8 : 8 ≤ k
    · have hl : 4 ≤ Nat.clog 2 (k+1) :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k*n-n ≤ 13)).trans
        (le_trans (by decide : 2^13 ≤ 256*8*4) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk8) hl))
    by_cases hk6 : 6 ≤ k
    · have hl : 3 ≤ Nat.clog 2 (k+1) :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
      have he : k*n-n ≤ 12 := by
        by_cases h1 : n = 1
        · subst n; rw [Nat.mul_one]; omega
        · omega
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
        (le_trans (by decide : 2^12 ≤ 256*6*3) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk6) hl))
    have hl : 1 ≤ Nat.clog 2 (k+1) := Nat.clog_pos (by decide) (by omega)
    have he : k*n-n ≤ 9 := by
      by_cases hn5 : 5 ≤ n
      · omega
      have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
      (le_trans (by decide : 2^9 ≤ 256*2*1) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hl))
  calc
    (2^n)^k = 2^(k*n-n)*2^n := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hsub, Nat.mul_comm n k]
    _ ≤ 256*k*Nat.clog 2 (k+1)*2^n := Nat.mul_le_mul_right _ hpow
    _ = _ := by rw [mul_right_comm]

/-- The canonical radius is 2^(-h/2), where h=q+kn. This also covers
pointwise error at most 2^(-h), since this last radius is smaller. -/
def CanonicalReads (idx : Fin ((2^n)^k) → Fin k → Fin (2^n))
    (f : Fin v → Fin ((2^n)^k)) (z : Fin v → Bool) (B : ℝ) : Prop :=
  ∃ (M b q : ℕ) (Z : Fin ((2^n)^k) → ℝ) (g : Fin v → ℤ),
    1 ≤ M ∧ 1 ≤ q ∧
    (M:ℝ)*(1+(b:ℝ)/((q+k*n : ℕ) : ℝ)) ≤ B ∧
    (fun i => (Z i : ℂ)) ∈ tensorBorder idx M ∧
    (∀ i, ∃ u : ℤ, (2:ℝ)^b * Z i = u) ∧
    (∀ i, |bit z i - (Z (f i) + (2:ℝ)^q * (g i : ℝ))| ≤
      (Real.sqrt ((2:ℝ)^(q+k*n)))⁻¹)

/-- Uniformity over the canonical budgets without any minimum size
restriction on q+kn. -/
theorem canonical_shattering_bound (idx : Fin ((2^n)^k) → Fin k → Fin (2^n))
    (hk : 2 ≤ k) (hn : 1 ≤ n) (f : Fin v ↪ Fin ((2^n)^k))
    (B : ℝ) (hB : 1 ≤ B) (hsh : ∀ z, CanonicalReads idx f z B) :
    (v:ℝ) ≤ 256*k*(2:ℝ)^n*Nat.clog 2 (k+1)*B := by
  by_cases hs : k*n ≤ 14
  · have hv : v ≤ (2^n)^k := by simpa using Fintype.card_le_of_injective f f.injective
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hB)
    exact_mod_cast (hv.trans (short_tensor_bound hk hn hs))
  have hN : 2 ≤ 2^n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  suffices hh : ∀ z, TensorReads idx f z false B by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tensor_tolerance_bound idx hk hN f B hB hh
  intro z
  obtain ⟨M,b,q,Z,g,hM,hq,hbudget,hborder,hgrid,herr⟩ := hsh z
  have hlarge : 16 ≤ q+k*n := by omega
  refine ⟨M,b,q,2^q,Real.sqrt ((2:ℝ)^(q+k*n)),Z,g,hM,hq,le_rfl,?_,?_,hborder,hgrid,?_⟩
  · rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hlarge
  · have hscale : scale false q (Real.sqrt ((2:ℝ)^(q+k*n))) = ((q+k*n : ℕ) : ℝ) := by
      simp only [scale, Bool.false_eq_true, if_false, Real.log_sqrt (by positivity : 0 ≤
        (2:ℝ)^(q+k*n)), Real.log_pow]
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      field_simp
    rw [hscale]
    exact hbudget
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using herr

/-- The smaller budget for entrywise accuracy 2^(-h), h = q+kn. -/
def PointwiseReads (idx : Fin ((2^n)^k) → Fin k → Fin (2^n))
    (f : Fin v → Fin ((2^n)^k)) (z : Fin v → Bool) (B : ℝ) : Prop :=
  ∃ (M b q : ℕ) (Z : Fin ((2^n)^k) → ℝ) (g : Fin v → ℤ),
    1 ≤ M ∧ 1 ≤ q ∧
    (M:ℝ)*(1+(b:ℝ)/(2*((q+k*n : ℕ) : ℝ))) ≤ B ∧
    (fun i => (Z i : ℂ)) ∈ tensorBorder idx M ∧
    (∀ i, ∃ u : ℤ, (2:ℝ)^b * Z i = u) ∧
    (∀ i, |bit z i - (Z (f i) + (2:ℝ)^q * (g i : ℝ))| ≤ ((2:ℝ)^(q+k*n))⁻¹)

/-- Theorem 1.2, pointwise estimate including small exponents. -/
theorem pointwise_shattering_bound (idx : Fin ((2^n)^k) → Fin k → Fin (2^n))
    (hk : 2 ≤ k) (hn : 1 ≤ n) (f : Fin v ↪ Fin ((2^n)^k))
    (B : ℝ) (hB : 1 ≤ B) (hsh : ∀ z, PointwiseReads idx f z B) :
    (v:ℝ) ≤ 256*k*(2:ℝ)^n*Nat.clog 2 (k+1)*B := by
  by_cases hs : k*n ≤ 14
  · have hv : v ≤ (2^n)^k := by simpa using Fintype.card_le_of_injective f f.injective
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hB)
    exact_mod_cast (hv.trans (short_tensor_bound hk hn hs))
  have hN : 2 ≤ 2^n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  suffices hh : ∀ z, TensorReads idx f z false B by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tensor_tolerance_bound idx hk hN f B hB hh
  intro z
  obtain ⟨M,b,q,Z,g,hM,hq,hbudget,hborder,hgrid,herr⟩ := hsh z
  have hlarge : 8 ≤ q+k*n := by omega
  refine ⟨M,b,q,2^q,(2:ℝ)^(q+k*n),Z,g,hM,hq,le_rfl,?_,?_,hborder,hgrid,?_⟩
  · exact pow_le_pow_right₀ (by norm_num) hlarge
  · have hscale : scale false q ((2:ℝ)^(q+k*n)) = 2*((q+k*n : ℕ) : ℝ) := by
      simp only [scale, Bool.false_eq_true, if_false, Real.log_pow]
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      field_simp
    rw [hscale]
    exact hbudget
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using herr

end
end Capacity
