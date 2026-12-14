import Geometry.MaskColumns

/-! Cost of the modular observations with a fixed mask for each column.
The parametrising space and the perturbation polynomials may change
with the observed binary table. -/
noncomputable section
namespace TensorLimits.MaskColumns
open MaskLengths Function
open scoped Classical
variable {r s w b d : ℕ} {X J : Type} [Fintype J] [Fintype X]

def Observable (s w b d : ℕ) (I : J → Finset (Fin r))
    (u : (j : J) → ↥(I j) → ℤ) : Prop :=
  (∀ j i, u j i = 0 ∨ u j i = 1) ∧
  ∃ (v g e : (j : J) → ↥(I j) → ℤ)
    (A : ℚ → Matrix (Fin r) (Fin s) ℚ)
    (f : (j : J) → ↥(I j) → Polynomial ℚ) (bad : Finset ℚ),
    (∀ j i, (2:ℤ)^d * |e j i| ≤ (2:ℤ)^b) ∧
    (∀ j i, v j i = (2:ℤ)^b * (u j i + w * g j i) + e j i) ∧
    (∀ j i, (f j i).eval 0 = (v j i : ℚ)) ∧
    (∀ z, z ∉ bad → ∀ j, RatioPivot.proj (A z) (I j) (fun i => (f j i).eval z))

theorem permitted {I : J → Finset (Fin r)} {u : (j : J) → ↥(I j) → ℤ}
    (h : Observable s w b d I u) :
    ∃ A : ℕ → Matrix (Fin r) (Fin s) ℚ, ∀ j, allowed w b d A (I j) (u j) := by
  obtain ⟨hu,v,g,e,A,f,bad,he,hv,h0,hf⟩ := h
  let m := modulus w b d
  choose z hz using fun p : ↥m.primeFactors =>
    MaskSum.specialize (a:=m.factorization p.val)
      (Nat.prime_of_mem_primeFactors p.property) A I v f h0 bad hf
  let B (p : ℕ) := if hp : p ∈ m.primeFactors then A (z ⟨p,hp⟩) else 0
  refine ⟨B,fun j => ⟨hu j,v j,g j,e j,he j,hv j,?_⟩⟩
  intro p hp
  rw [show B p = A (z ⟨p,hp⟩) from dif_pos hp]
  exact (hz ⟨p,hp⟩).2 j

def bits (r s w b d n : ℕ) :=
  MaskCode.width r s (modulus w b d) +
    (12*(b+max w.log2 d)*s*n / max w.log2 d + 1)

/-- Across arbitrary rational perturbations the cost of describing the
common module lists is paid once for the entire array. -/
theorem modular_columns (hw : 2 ≤ w) (hd : 8 ≤ d)
    (I : J → Finset (Fin r)) (u : X → (j : J) → ↥(I j) → ℤ)
    (hi : Injective u) (ho : ∀ x, Observable s w b d I (u x)) :
    Fintype.card X ≤ 2^bits r s w b d (Fintype.card J) := by
  choose A hA using fun x => permitted (ho x)
  obtain ⟨write,read,hread⟩ := MaskCode.encode r s (pos hw b d)
  unfold bits
  rw [Nat.pow_add]
  refine RatioEncoding.split_count (fun x => write (A x)) ?_ ?_
  · intro T _ v hv
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
      Fintype.card_le_of_injective _ hv
  · intro code T _ v hv hc
    by_cases h : Nonempty T
    · obtain ⟨t⟩ := h
      have hall (y : T) (j : J) : allowed w b d (A (v t)) (I j) (u (v y) j) := by
        obtain ⟨hb,V,G,E,h1,h2,h3⟩ := hA (v y) j
        refine ⟨hb,V,G,E,h1,h2,?_⟩
        have eq : write (A (v t)) = write (A (v y)) := (hc t).trans (hc y).symm
        rw [← hread, eq, hread]
        exact h3
      have hD : 0 < max w.log2 d := by omega
      apply (Nat.pow_le_pow_iff_left hD.ne').mp
      apply (array hw hd (A (v t)) I (fun y => u (v y)) (hi.comp hv) hall).trans
      rw [← Nat.pow_mul,Nat.mul_comm (_ / _ + 1)]
      exact Nat.pow_le_pow_right (by decide) (Nat.lt_mul_div_succ _ hD).le
    · haveI : IsEmpty T := not_nonempty_iff.mp h
      rw [Fintype.card_eq_zero]
      exact Nat.zero_le _

end TensorLimits.MaskColumns
