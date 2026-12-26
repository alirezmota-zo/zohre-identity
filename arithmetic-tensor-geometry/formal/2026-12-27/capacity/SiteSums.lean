import LiftedRange

/-! Explicit additive structure of the mixed-radix address. -/
noncomputable section
namespace Twelve.Concrete
open Finset

section Additive
variable {S Z : Type} [Fintype S]

def IsSum (f : (S → Z) → ℕ) : Prop :=
  ∃ w : S → Z → ℕ, ∀ x, ∑ s, w s (x s) = f x

theorem IsSum.weighted {T : Type} [Fintype T] (s : T → S) (w : T → Z → ℕ) :
    IsSum (fun x => ∑ i, w i (x (s i))) := by
  classical
  refine ⟨fun j z => ∑ i, if s i = j then w i z else 0, ?_⟩
  intro x
  rw [sum_comm]
  simp

theorem IsSum.add {f g : (S → Z) → ℕ} (hf : IsSum f) (hg : IsSum g) :
    IsSum (fun x => f x + g x) := by
  obtain ⟨w,hw⟩ := hf
  obtain ⟨u,hu⟩ := hg
  refine ⟨fun j z => w j z + u j z, ?_⟩
  intro x
  rw [sum_add_distrib,hw,hu]

theorem IsSum.scale (n : ℕ) {f : (S → Z) → ℕ} (hf : IsSum f) :
    IsSum (fun x => n * f x) := by
  obtain ⟨w,hw⟩ := hf
  refine ⟨fun j z => n * w j z, ?_⟩
  intro x
  rw [← mul_sum,hw]

theorem IsSum.integral {f : (S → Z) → ℕ} (hf : IsSum f) :
    ∃ w : S → Z → ℤ, ∀ x, ∑ s, w s (x s) = (f x:ℤ) := by
  obtain ⟨w,hw⟩ := hf
  refine ⟨fun j z => w j z, ?_⟩
  intro x
  rw [← Nat.cast_sum,hw]
end Additive

abbrev Grid (Q j u v : ℕ) := Fin (j+(u+v+1)) → Fin (2*Q)
variable {Q j u v A : ℕ}

def prefixPart (x : Grid Q j u v) : Fin j → Fin (2*Q) :=
  fun t => x (t.castAdd (u+v+1))

def suffix (x : Grid Q j u v) : Labels Q u v := fun t => x (t.natAdd j)

theorem suffix_sum (Q j u : ℕ) (h : Coeff (v+1) (ZMod A)) :
    IsSum (fun x : Grid Q j u v => packed h (suffix x)) := by
  unfold packed binary checksum
  apply IsSum.add
  · apply IsSum.add
    · apply IsSum.scale
      exact IsSum.weighted (fun i : Fin u => (i.castAdd (v+1)).natAdd j)
        (fun i (z : Fin (2*Q)) => 2 ^ i.val * (low z).val)
    · exact IsSum.weighted (fun i : Fin (v+1) => (i.natAdd u).natAdd j)
        (fun i (z : Fin (2*Q)) => if parity z then (h i).val else 0)
  · apply IsSum.scale
    apply IsSum.add
    · exact IsSum.weighted (fun i : Fin (u+v) => i.succ.natAdd j)
        (fun i (z : Fin (2*Q)) => Q ^ i.val * (high z).val)
    · exact IsSum.weighted (fun _ : Fin (u+v) => (0 : Fin (u+v+1)).natAdd j)
        (fun i (z : Fin (2*Q)) => Q ^ i.val * (high z).val)

theorem address_sum (Q j u : ℕ) (h : Coeff (v+1) (ZMod A)) :
    ∃ w : Fin (j+(u+v+1)) → Fin (2*Q) → ℤ, ∀ x : Grid Q j u v,
      ∑ s, w s (x s) =
        ((radix (prefixPart x) + 2*(2*Q)^j*packed h (suffix x) : ℕ) : ℤ) := by
  apply IsSum.integral
  apply IsSum.add
  · exact IsSum.weighted (fun i : Fin j => i.castAdd (u+v+1))
      (fun i (z : Fin (2*Q)) => (2*Q)^i.val * z.val)
  · exact IsSum.scale _ (suffix_sum Q j u h)

#print axioms IsSum.weighted
#print axioms IsSum.add
#print axioms IsSum.scale
#print axioms IsSum.integral
#print axioms suffix_sum
#print axioms address_sum
end Twelve.Concrete
end
