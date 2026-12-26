import SiteSums
import EmptyIntervals

/-! Concrete block data on all N-ary words, where N = 2Q. -/
noncomputable section
namespace Twelve.Concrete
open Finset

variable {Q j u v A : ℕ} [NeZero A]

def writers (j u v : ℕ) : Finset (Fin (j+(u+v+1))) :=
  univ.image (Fin.natAdd j)

theorem writer_mem (j : ℕ) (i : Fin (u+v+1)) : i.natAdd j ∈ writers j u v :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

instance writer_nonempty (j u v : ℕ) : Nonempty ↥(writers j u v) :=
  ⟨⟨Fin.natAdd j 0, writer_mem j 0⟩⟩

theorem decode (Q j u v : ℕ) :
    ∀ t : Fin (v+1), ∃ (s : writers j u v) (d : Fin (2*Q) → ZMod 2),
      ∀ x : Grid Q j u v, bit (tail (suffix x) t) = d (x s.val) := by
  intro t
  exact ⟨⟨(t.natAdd u).natAdd j,writer_mem j _⟩,fun z => bit (parity z),fun _ => rfl⟩

def blocks (Q j : ℕ) (hv : v+1 ≤ 2^u) (h : Coeff (v+1) (ZMod A)) :
    BlockData (Fin (u+v+1) → Fin Q) (fun (x : Grid Q j u v) s => x s)
      (writers j u v) (fun x => tail (suffix x)) h ((2*Q)^j) (span₁ Q u v A) where
  A := (address_sum Q j u h).choose
  p := fun x => radix (prefixPart x)
  q := fun x => packed h (suffix x)
  residue := fun n => ((n % span₂ u A : ℕ) : ZMod A)
  group := fun x => digits (suffix x)
  plo := fun x => radix_lt (prefixPart x)
  qlo := fun x => packed_lt hv h (suffix x)
  add := (address_sum Q j u h).choose_spec
  hash := fun x => packed_hash hv h (suffix x)
  separate := by
    intro x y e s hs
    obtain ⟨i,_,hi⟩ := mem_image.mp s.property
    rw [← hi] at hs
    exact packed_separate hv h e i hs
  inject := by
    intro x y ep eq ed et
    have hp := radix_injective ep
    have hs := packed_inj hv h eq ed et
    funext i
    exact Fin.addCases (m:=j) (n:=u+v+1) (fun t => congrFun hp t)
      (fun t => congrFun hs t) i

#print axioms writer_mem
#print axioms writer_nonempty
#print axioms decode
#print axioms blocks
end Twelve.Concrete
end
