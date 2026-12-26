import CoverageInput
import WitnessMass

/-! Twelve products on the full binary-tensor domain at arbitrary integer
modulus. The address family and precision are chosen before the target. -/
namespace Twelve.Concrete
open Finset

theorem circuit_input {m : ℕ} (hm : 1024 ≤ m) : CircuitInput m :=
  of_local hm (dyadic_counts _ _)

theorem full_coverage {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {w : ℤ} {K : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) :
    ∃ b : ℕ, (b:ℝ) ≤ 12288 * scale w K * (((2^n)^k / 2^n):ℕ) / (k:ℝ) ∧
      ∀ T : (Fin k → Fin (2^n)) → ℤ, Reads (fun x s => x s) w K b T :=
  twelve_products hn hk (fun _ => circuit_input (by omega)) hw hK

/-- Corollary on twelve products, with an explicit binary target
and pointwise inequalities equivalent to the maximum-norm bound. -/
theorem binary_coverage {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {w : ℤ} {K : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) :
    ∃ b : ℕ, (b:ℝ) ≤ 12288 * max (Real.log w / Real.log 2) (Real.log K / Real.log 2) *
      (((2^n)^k / 2^n):ℕ) / (k:ℝ) ∧
    ∀ T : (Fin k → Fin (2^n)) → Bool,
      ∃ (u : Fin 12 → Fin k → Fin (2^n) → ℚ) (g y : (Fin k → Fin (2^n)) → ℤ),
        ∀ x, let z := ∑ l : Fin 12, ∏ i, u l i (x i)
             (2:ℚ)^b * z = y x ∧
             |((T x).toNat:ℝ) - (z:ℝ) - (w:ℝ) * g x| ≤ 1/K := by
  obtain ⟨b,hb,all⟩ := full_coverage hn hk hw hK
  refine ⟨b,hb,?_⟩
  intro T
  obtain ⟨u,g,y,h⟩ := all (fun x => (T x).toNat)
  refine ⟨u,g,y,?_⟩
  intro x
  refine ⟨(h x).1,?_⟩
  simpa only [Int.cast_natCast, sub_sub, one_div] using (h x).2.le

#print axioms circuit_input
#print axioms full_coverage
#print axioms binary_coverage
end Twelve.Concrete
