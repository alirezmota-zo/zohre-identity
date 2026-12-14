import Geometry.MachineBlocks

/-! # Two half-length runs with a linear cost for changing windows -/
noncomputable section
namespace TensorLimits.Machine
open scoped Classical
variable {I Q Γ X : Type} {w R : ℕ} {m : Machine I Q Γ}

lemma Window.weaken {L M : Set (X → Prop)} {b : X → I → ℤ} {c : X → Config I Q Γ}
    (h : Window w b c L) (hL : L ⊆ M) : Window w b c M :=
  ⟨hL h.yes,hL h.no,fun a => hL (h.state a),fun i j hj a => hL (h.data i j hj a)⟩

def LocalRun (m : Machine I Q Γ) (w R : ℕ) :=
  ∀ (X : Type) (b : X → I → ℤ) (c : X → Config I Q Γ) (L : Set (X → Prop)) (t : ℕ), t ≤ w →
    centre w b c → Window w b c L →
    ∃ M, Adds L M R ∧ Window w b (fun x => run m t (c x)) M

variable [Fintype I] [Fintype Γ]

def routing (I Γ : Type) [Fintype I] [Fintype Γ] := 48*Fintype.card I + 24*rows I Γ

lemma half (h : LocalRun m w R) (b : X → I → ℤ) (c : X → Config I Q Γ)
    (L : Set (X → Prop)) (t : ℕ) (ht : t ≤ w) (hn : Near w b c)
    (hl : Window (2*w) b c L) :
    ∃ M, Adds L M (R+routing I Γ*w) ∧ Window (2*w) b (fun x => run m t (c x)) M := by
  obtain ⟨A,ha,hd⟩ := select_blocks hl hn
  obtain ⟨B,hb,hB⟩ := shrink (hl.weaken ha.sub) hd
  obtain ⟨C,hc,hC⟩ := h X _ c B t ht (near_anchor hn) hB
  obtain ⟨M,hm,hM⟩ := expand m ht hn (hl.weaken ((ha.trans hb).trans hc).sub)
    (fun i d => (hb.trans hc).sub (hd i d)) hC
  exact ⟨M,(((ha.trans hb).trans hc).trans hm).mono
    (by unfold routing;exact le_of_eq (by ring)),hM⟩

lemma double (h : LocalRun m w R) : LocalRun m (2*w) (2*(R+routing I Γ*w)) := by
  intro X b c L t ht hctr hL
  let s := min t w
  have hs : s ≤ w := min_le_right _ _
  have hsn : Near w b c := by
    intro x i
    have := hctr x i
    omega
  obtain ⟨A,ha,hA⟩ := half h b c L s hs hsn hL
  have hn : Near w b (fun x => run m s (c x)) := by
    intro x i
    have := hctr x i
    have := drift m s (c x) i
    dsimp only
    omega
  obtain ⟨M,hm,hM⟩ := half h b _ A (t-s) (by unfold s;omega) hn hA
  refine ⟨M,(ha.trans hm).mono (by omega),?_⟩
  simp only [←run_add, Nat.add_sub_of_le (show s ≤ t from min_le_left _ _)] at hM
  exact hM

lemma dyadic (h : LocalRun m 1 R) (k : ℕ) :
    LocalRun m (2^k) ((R+routing I Γ*k)*2^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    convert double ih using 1
    · rw [pow_succ']
    · rw [pow_succ'];ring

end TensorLimits.Machine
