import Geometry.MaskPrime
import Mathlib.Data.Nat.Factorization.Basic

/-! A local description at each prime power gives a joint bound, even
when the rational matrix varies with the prime. -/
namespace TensorLimits.MaskCRT

def member {r s : ℕ} (m : ℕ) (A : ℕ → Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r))
    (v : ↥I → ℤ) : Prop :=
  ∀ p ∈ m.primeFactors, RatioModules.projected p (m.factorization p) (A p) I
    (fun i => (v i : ℚ))

private theorem assemble {m : ℕ} (hm : 0 < m) {z : ℤ}
    (h : ∀ p ∈ m.primeFactors, (↑(p^m.factorization p) : ℤ) ∣ z) :
    (m : ℤ) ∣ z := by
  apply Int.natCast_dvd.mpr
  by_cases hz : z.natAbs = 0
  · rw [hz]
    exact dvd_zero m
  apply (Nat.factorization_le_iff_dvd hm.ne' hz).mp
  intro p
  by_cases hp : p ∈ m.primeFactors
  · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hz).mp
      (Int.natCast_dvd.mp (h p hp))
  · have he : m.factorization p = 0 := by
      by_cases hpr : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd
          (fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, hm.ne'⟩))
      · exact Nat.factorization_eq_zero_of_not_prime _ hpr
    exact he.le.trans (Nat.zero_le _)

/-- The empty factor set when m = 1 produces one possible code. -/
theorem count {r s m : ℕ} {X : Type} [Fintype X] (hm : 0 < m)
    (A : ℕ → Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r)) (v : X → ↥I → ℤ)
    (hv : ∀ x, member m A I (v x))
    (h : ∀ x y, (∀ i, (m:ℤ) ∣ v x i - v y i) → x = y) :
    Fintype.card X ≤ m^s := by
  have he (p : ↥m.primeFactors) :
      ∃ code : X → Fin ((p.val^m.factorization p.val)^s),
        ∀ x y, code x = code y → ∀ i, (↑(p.val^m.factorization p.val) : ℤ) ∣ v x i - v y i :=
    MaskPrime.encode (Nat.prime_of_mem_primeFactors p.property) (A p.val) I v
      (fun x => hv x p.val p.property)
  choose code hcode using he
  have hi : Function.Injective (fun x p => code p x) := by
    intro x y heq
    exact h x y (fun i => assemble hm (fun p hp => hcode ⟨p,hp⟩ x y (congrFun heq ⟨p,hp⟩) i))
  refine (Fintype.card_le_of_injective _ hi).trans_eq ?_
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_pow, ← Nat.prod_pow_primeFactors_factorization hm.ne']

end TensorLimits.MaskCRT
