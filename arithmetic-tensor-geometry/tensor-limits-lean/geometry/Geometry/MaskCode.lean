import Geometry.MaskCRT
import Mathlib.Data.Fintype.Sigma

/-! All prime-power membership predicates for a fixed modulus fit into
a single bit string. Its length only uses the matrix shape and the bit
length of the modulus. The matrix may vary from prime to prime. -/
namespace TensorLimits.MaskCode

def width (r s m : ℕ) := m.log2 * RatioBits.width r s m.log2 m

variable {m : ℕ}

theorem prime_count (hm : 0 < m) : m.primeFactors.card ≤ m.log2 := by
  apply (Nat.le_log2 hm.ne').mpr
  calc
    _ = ∏ _p ∈ m.primeFactors, (2 : ℕ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod' (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem local_width (r s : ℕ) (hm : 0 < m) {p : ℕ} (hp : p ∈ m.primeFactors) :
    RatioBits.width r s (m.factorization p) p ≤ RatioBits.width r s m.log2 m := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have h₁ : p.log2 ≤ m.log2 := (Nat.le_log2 hm.ne').mpr
    ((Nat.log2_self_le prime.ne_zero).trans (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)))
  have h₂ : m.factorization p ≤ m.log2 := (Nat.le_log2 hm.ne').mpr
    ((Nat.pow_le_pow_left prime.two_le _).trans
      (Nat.le_of_dvd hm ((prime.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl)))
  unfold RatioBits.width
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left h₂ _) (Nat.mul_le_mul (Nat.succ_le_succ h₁) (Nat.succ_le_succ h₂))) _)

/-- The same string supports every restriction of the rows and every
integral query vector. This is a size bound with an existential decoder. -/
theorem encode (r s : ℕ) (hm : 0 < m) :
    ∃ (write : (ℕ → Matrix (Fin r) (Fin s) ℚ) → Fin (width r s m) → Bool)
      (read : (Fin (width r s m) → Bool) → (I : Finset (Fin r)) → (↥I → ℤ) → Prop),
      ∀ A I, read (write A) I = MaskCRT.member m A I := by
  classical
  let w (p : ↥m.primeFactors) := RatioBits.width r s (m.factorization p.val) p.val
  let D := Σ p : ↥m.primeFactors, Fin (w p)
  have size : Fintype.card D ≤ Fintype.card (Fin (width r s m)) := by
    simp only [D,Fintype.card_sigma,Fintype.card_fin]
    calc
      _ ≤ ∑ _ : ↥m.primeFactors, RatioBits.width r s m.log2 m :=
        Finset.sum_le_sum (fun p _ => local_width r s hm p.property)
      _ = m.primeFactors.card * RatioBits.width r s m.log2 m := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (prime_count hm)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  choose wr rd hwr using (fun p : ↥m.primeFactors =>
    RatioModules.lemma_7_2 r s (m.factorization p.val)
      (Nat.prime_of_mem_primeFactors p.property))
  let write (A : ℕ → Matrix (Fin r) (Fin s) ℚ) :=
    Function.extend e (fun i : D => wr i.1 (A i.1.val) i.2) (fun _ => false)
  let part (b : Fin (width r s m) → Bool) (p : ↥m.primeFactors) :=
    fun i : Fin (w p) => b (e ⟨p,i⟩)
  have readback (A) (p : ↥m.primeFactors) :
      part (write A) p = wr p (A p.val) := by
    funext i
    exact e.injective.extend_apply _ _ ⟨p,i⟩
  refine ⟨write,fun b I v => ∀ p : ↥m.primeFactors,
    rd p (part b p) I (fun i => (v i : ℚ)),?_⟩
  intro A I
  funext v
  simp only [readback,hwr,MaskCRT.member,RatioModules.projected,Subtype.forall]

end TensorLimits.MaskCode
