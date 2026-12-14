import Capacity.Tensors

/-!
# Shattering with normalized Frobenius error

The error vector is defined on the full set of tensor positions. The
equation relating the output to the desired bits is required only on the
positions being tested. Thus every full representation with bounded
root mean square error supplies such a witness on each restriction.
-/

namespace Capacity
open Finset
noncomputable section

variable {n k v : ℕ}

/-- A low-border-rank grid output with root mean square error at most
2^(-(q+kn)), written with squared norms to avoid a division by √D. -/
def RMSReads (idx : Fin ((2^n)^k) → Fin k → Fin (2^n))
    (f : Fin v → Fin ((2^n)^k)) (z : Fin v → Bool) (B : ℝ) : Prop :=
  ∃ (M b q : ℕ) (Z e : Fin ((2^n)^k) → ℝ) (g : Fin v → ℤ),
    1 ≤ M ∧ 1 ≤ q ∧
    (M:ℝ)*(1+(b:ℝ)/((q+k*n : ℕ) : ℝ)) ≤ B ∧
    (fun i => (Z i : ℂ)) ∈ tensorBorder idx M ∧
    (∀ i, ∃ u : ℤ, (2:ℝ)^b * Z i = u) ∧
    (∀ i, e (f i) = bit z i - (Z (f i) + (2:ℝ)^q * (g i : ℝ))) ∧
    (∑ i, (e i)^2) ≤ (↑((2^n)^k : ℕ) : ℝ) / ((2:ℝ)^(q+k*n))^2

/-- Since the number of entries is at most 2^(q+kn), the square of
every residual is at most 2^(-(q+kn)). -/
theorem rms_pointwise {q : ℕ} (e : Fin ((2^n)^k) → ℝ)
    (he : (∑ i, (e i)^2) ≤ (↑((2^n)^k : ℕ) : ℝ) / ((2:ℝ)^(q+k*n))^2)
    (i : Fin ((2^n)^k)) : |e i| ≤ (Real.sqrt ((2:ℝ)^(q+k*n)))⁻¹ := by
  have hd : (↑((2^n)^k : ℕ) : ℝ) ≤ (2:ℝ)^(q+k*n) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm n k]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  rw [← Real.sqrt_inv]
  apply Real.abs_le_sqrt
  calc
    (e i)^2 ≤ ∑ j, (e j)^2 := single_le_sum (f := fun j => (e j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ _ := he
    _ ≤ (2:ℝ)^(q+k*n) / ((2:ℝ)^(q+k*n))^2 :=
      div_le_div_of_nonneg_right hd (sq_nonneg _)
    _ = _ := by field_simp

theorem rms_to_canonical (idx : Fin ((2^n)^k) → Fin k → Fin (2^n))
    (f : Fin v → Fin ((2^n)^k)) (z : Fin v → Bool) (B : ℝ)
    (h : RMSReads idx f z B) : CanonicalReads idx f z B := by
  obtain ⟨M,b,q,Z,e,g,hM,hq,hbudget,hborder,hgrid,hlink,he⟩ := h
  refine ⟨M,b,q,Z,g,hM,hq,hbudget,hborder,hgrid,?_⟩
  intro i
  rw [← hlink i]
  exact rms_pointwise e he (f i)

/-- Shattering bound for arbitrary complex border-rank approximations
with the canonical normalized Frobenius tolerance. -/
theorem rms_shattering_bound (idx : Fin ((2^n)^k) → Fin k → Fin (2^n))
    (hk : 2 ≤ k) (hn : 1 ≤ n) (f : Fin v ↪ Fin ((2^n)^k))
    (B : ℝ) (hB : 1 ≤ B) (hsh : ∀ z, RMSReads idx f z B) :
    (v:ℝ) ≤ 256*k*(2:ℝ)^n*Nat.clog 2 (k+1)*B :=
  canonical_shattering_bound idx hk hn f B hB
    (fun z => rms_to_canonical idx f z B (hsh z))

end
end Capacity
