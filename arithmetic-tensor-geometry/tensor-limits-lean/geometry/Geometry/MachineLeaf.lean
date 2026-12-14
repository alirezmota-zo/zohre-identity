import Geometry.MachineWindow

/-! # One machine transition in a constant number of gates

A width-one central block identifies the head position. The symbols under
the heads and the old state determine all changes by finite lookup tables. -/
noncomputable section
namespace TensorLimits.Machine
open scoped Classical

theorem leaf {I Q Γ : Type} [Fintype I] [Fintype Q] [Fintype Γ] (m : Machine I Q Γ) :
    ∃ C : ℕ, ∀ {X : Type} (b : X → I → ℤ) (c : X → Config I Q Γ) (L : Set (X → Prop)),
      centre 1 b c → Window 1 b c L →
      ∃ M, Adds L M C ∧ Window 1 b (fun x => step m (c x)) M := by
  let r := 2*Fintype.card Q*Fintype.card (I → Γ)
  refine ⟨Fintype.card I * Fintype.card (I → Γ) + r*Fintype.card Q + r*rows I Γ*1, ?_⟩
  intro X b c L hc hw
  have hh (x : X) (i : I) : (c x).head i = b x i := by
    have := hc x i
    omega
  have hread (a : I → Γ) (i : I) : (fun x => read (c x) i = a i) ∈ L := by
    simpa only [read,hh,cell,add_zero] using hw.data i 0 (by unfold block; omega) (some (a i))
  obtain ⟨A,ha,hR⟩ := batch (fun a : I → Γ => fun x => read (c x) = a)
    (fun a => gather (fun x => read (c x)) a (hread a) hw.yes)
  have hctrl (a : Q) : ∃ M, Adds A M r ∧ (fun x => (step m (c x)).state = a) ∈ M :=
    table (fun x => (c x).state) (fun x => read (c x)) (fun s v => m.control s v = a)
      (fun i => ha.sub (hw.state i)) hR (ha.sub hw.no)
  obtain ⟨B,hb,hS⟩ := batch _ hctrl
  have hab := ha.trans hb
  have hlookup (R : Q → (I → Γ) → Prop) :
      ∃ M, Adds B M r ∧ (fun x => R (c x).state (read (c x))) ∈ M :=
    table _ _ R (fun i => hab.sub (hw.state i)) (fun a => hb.sub (hR a)) (hab.sub hw.no)
  have hdata (i : I) (j : ℤ) (hj : block 1 j) (a : Option Γ) :
      ∃ M, Adds B M r ∧ (fun x => cell (step m (c x)) i (b x i+j) a) ∈ M := by
    cases a with
    | none =>
      simpa only [cell,step,hh,add_right_inj] using hlookup (fun s v => m.move s v i = j)
    | some a =>
      by_cases h : j = 0
      · simpa only [h,cell,step,hh,add_zero,if_true] using hlookup (fun s v => m.write s v i = a)
      · refine ⟨B,(Adds.refl _).mono (Nat.zero_le _),?_⟩
        simpa [cell,step,hh,h] using hab.sub (hw.data i j hj (some a))
  obtain ⟨M,hm,hw'⟩ := build_window (hab.sub hw.yes) (hab.sub hw.no) hS hdata
  exact ⟨M,hab.trans hm,hw'⟩

end TensorLimits.Machine
