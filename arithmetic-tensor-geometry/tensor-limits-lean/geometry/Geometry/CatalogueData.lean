import Geometry.CertifiedFamily
import Mathlib.Logic.Encodable.Pi

/-! Enumeration by finite rank certificates for Theorem 3.2.
The only access to a real parameter is a test on three natural numbers.
The last argument represents finite evidence for a strict comparison. -/
namespace TensorLimits.Catalogue
open TensorLimits.Lifts
open Finset

abbrev Test := ℕ → ℕ → ℕ → Bool

def Correct (check : Test) (a : ℝ) : Prop :=
  ∀ d r : ℕ, 2 ≤ d → ((∃ j, check d r j = true) ↔ (r:ℝ) < (d:ℝ)^a)

open Classical in
noncomputable def oracle (a : ℝ) : Test :=
  fun d r _ => decide ((r:ℝ) < (d:ℝ)^a)

theorem oracle_correct (a : ℝ) : Correct (oracle a) a := by
  intro d r _
  simp [oracle]

abbrev Factor (d r : ℕ) := Fin r → Fin d → ℚ
abbrev Raw := Σ d : ℕ, Σ r : ℕ, ℕ × Factor d r × Factor d r × Factor d r
abbrev Item := Σ d : ℕ, Cube (Fin d)

def size (s : Raw) := s.1
def rank (s : Raw) := s.2.1
def value (s : Raw) (x y z : Fin s.1) : ℚ :=
  ∑ i : Fin s.2.1, s.2.2.2.1 i x * s.2.2.2.2.1 i y * s.2.2.2.2.2 i z

def lift (s : Raw) : Cube (Fin s.1) := fun x y z => (value s x y z).floor
def tensor (s : Raw) : Cube (Fin s.1) := fun x y z => lift s x y z % 2
def item (s : Raw) : Item := ⟨s.1,tensor s⟩

def valid (check : Test) (s : Raw) :=
  2 ≤ s.1 ∧ check s.1 s.2.1 s.2.2.1 = true ∧
    ∀ x y z : Fin s.1, (lift s x y z : ℚ) = value s x y z

instance (check : Test) (s : Raw) : Decidable (valid check s) :=
  by unfold valid; infer_instance

def zeroItem : Item := ⟨2,0⟩
def select (check : Test) (i : ℕ) : Item :=
  match Encodable.decode (α:=Raw) i with
  | none => zeroItem
  | some s => if valid check s then item s else zeroItem

def Certified (a : ℝ) (s : Item) :=
  2 ≤ s.1 ∧ IsBinary s.2 ∧ ∃ r, HasLift s.2 2 r ∧ (r:ℝ) < (s.1:ℝ)^a

theorem zero_certified (a : ℝ) : Certified a zeroItem := by
  refine ⟨by decide,fun _ _ _ => Or.inl rfl,0,⟨0,fun _ _ _ => by simp [zeroItem], cp_zero⟩,?_⟩
  simp [zeroItem]
  positivity

variable {a : ℝ} {check : Test}

theorem valid_certified (hc : Correct check a) (s : Raw) (hs : valid check s) :
    Certified a (item s) := by
  refine ⟨hs.1,?_,s.2.1,⟨lift s,?_,?_⟩,(hc _ _ hs.1).mp ⟨_,hs.2.1⟩⟩
  · intro x y z
    change lift s x y z % 2 = 0 ∨ lift s x y z % 2 = 1
    omega
  · intro x y z
    change (2:ℤ) ∣ lift s x y z % 2 - lift s x y z
    refine ⟨-(lift s x y z / 2),by omega⟩
  · exact ⟨Fin s.2.1,inferInstance,Fintype.card_fin _,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2,hs.2.2⟩

theorem selected (hc : Correct check a) (i : ℕ) : Certified a (select check i) := by
  unfold select
  split
  · exact zero_certified _
  · rename_i s _
    split
    · exact valid_certified hc s (by assumption)
    · exact zero_certified _

theorem select_encoded {s : Raw} (h : valid check s) :
    select check (Encodable.encode s) = item s := by
  unfold select
  rw [Encodable.encodek]
  exact if_pos h

set_option maxHeartbeats 800000 in
theorem enumerated (hc : Correct check a) (d : ℕ) (P : Cube (Fin d))
    (hd : 2 ≤ d) (hb : IsBinary P) (hh : ∃ r, HasLift P 2 r ∧ (r:ℝ) < (d:ℝ)^a) :
    ∃ i, select check i = ⟨d,P⟩ := by
  obtain ⟨r,⟨A,ha,ι,fi,hι,x,y,z,hA⟩,hr⟩ := hh
  obtain ⟨j,hj⟩ := (hc d r hd).mpr hr
  let e := (Fintype.equivFinOfCardEq hι).symm
  let s : Raw := ⟨d,r,j,(fun i => x (e i)),(fun i => y (e i)),(fun i => z (e i))⟩
  have hv (i k l : Fin d) : value s i k l = (A i k l : ℚ) := by
    rw [hA]
    unfold value
    exact Fintype.sum_equiv e
      (fun t => x (e t) i * y (e t) k * z (e t) l) (fun t => x t i * y t k * z t l)
      (fun _ => rfl)
  have he (i k l : Fin d) : lift s i k l = A i k l := by
    unfold lift
    rw [hv, Rat.floor_intCast]
  have ht : valid check s := ⟨hd,hj,fun i k l => by rw [hv,he]⟩
  refine ⟨Encodable.encode s,?_⟩
  apply (select_encoded ht).trans
  have hp : tensor s = P := by
    funext i k l
    change lift s i k l % 2 = P i k l
    rw [he]
    have := ha i k l
    rcases hb i k l with h|h <;> omega
  exact congrArg (fun t : Cube (Fin d) => (⟨d,t⟩ : Item)) hp
end TensorLimits.Catalogue
