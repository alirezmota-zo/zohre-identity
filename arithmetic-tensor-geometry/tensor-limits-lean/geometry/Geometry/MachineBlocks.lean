import Geometry.MachineWindow

/-! # Moving between a tape window and a child window

Only four translations of each tape can occur. Each candidate cell is
therefore selected by a constant number of gates. Cells outside the
selected child window are restored from the previous parent window.
-/
noncomputable section
namespace TensorLimits.Machine
open scoped Classical
variable {I Q Γ X : Type} {L M : Set (X → Prop)}
    {w : ℕ} {b : X → I → ℤ} {c : X → Config I Q Γ}

def chooseBlock (w : ℕ) (b : X → I → ℤ) (c : X → Config I Q Γ) (x : X) (i : I) :=
  sector w ((c x).head i-b x i)

def anchor (w : ℕ) (b : X → I → ℤ) (c : X → Config I Q Γ) (x : X) (i : I) :=
  b x i + offset w (chooseBlock w b c x i)

def Near (w : ℕ) (b : X → I → ℤ) (c : X → Config I Q Γ) :=
  ∀ x i, b x i - w ≤ (c x).head i ∧ (c x).head i < b x i+3*w

lemma near_anchor (h : Near w b c) : centre w (anchor w b c) c := by
  intro x i
  have := h x i
  have hd := sector_spec w ((c x).head i-b x i) (by omega) (by omega)
  unfold anchor chooseBlock
  omega

lemma mux4 (f : X → Fin 4) (hf : ∀ d, (fun x => f x = d) ∈ L)
    (hz : (fun _ => False) ∈ L) (g : X → Prop)
    (hg : ∀ d, ∃ p ∈ L, ∀ x, f x = d → (p x ↔ g x)) :
    ∃ M, Adds L M 8 ∧ g ∈ M := by
  choose p hp he using hg
  obtain ⟨M,hm,h⟩ := combine (fun d x => f x = d) p hf hp hz
  refine ⟨M,by simpa using hm,?_⟩
  have h' : g = fun x => ∃ i, f x = i ∧ p i x := by
    funext x
    simp [he (f x) x rfl]
  rwa [h']

variable [Fintype I] [Fintype Γ]

omit [Fintype Γ] in
lemma select_blocks (h : Window (2*w) b c L) (hn : Near w b c) :
    ∃ M, Adds L M (48*Fintype.card I*w) ∧
      ∀ i d, (fun x => chooseBlock w b c x i = d) ∈ M := by
  let f := fun p : I × Fin 4 => fun x => chooseBlock w b c x p.1 = p.2
  suffices hh : ∀ p, ∃ M, Adds L M (2 * Fintype.card (Fin (3*(2*w)))) ∧ f p ∈ M by
    obtain ⟨M,hm,hf⟩ := batch f hh
    exact ⟨M,hm.mono (by simp;exact le_of_eq (by ring)),fun i d => hf (i,d)⟩
  rintro ⟨i,d⟩
  let j := fun k : Fin (3*(2*w)) => (k.val:ℤ)-↑(2*w : ℕ)
  let F := fun k x => cell (c x) i (b x i + j k) none
  let G := fun k (_ : X) => sector w (j k) = d
  obtain ⟨M,hm,hh⟩ := combine F G (L:=L) (fun k => h.data i _ (by unfold block j;omega) _)
    (fun k => const_mem h.yes h.no _) h.no
  refine ⟨M,hm,?_⟩
  have he : f (i,d) = fun x => ∃ k, F k x ∧ G k x := by
    funext x
    dsimp [F,G,f,cell,chooseBlock]
    apply propext
    constructor
    · intro hs
      have := hn x i
      obtain ⟨k,hk⟩ := block_fin (2*w) ((c x).head i-b x i) (by unfold block;omega)
      have he : j k = (c x).head i-b x i := hk
      exact ⟨k,by omega,by rw [he];exact hs⟩
    · rintro ⟨k,hk,hg⟩
      rw [show (c x).head i-b x i = j k by omega]
      exact hg
  rwa [he]

lemma shrink (h : Window (2*w) b c L)
    (hd : ∀ i d, (fun x => chooseBlock w b c x i = d) ∈ L) :
    ∃ M, Adds L M (8*rows I Γ*w) ∧ Window w (anchor w b c) c M := by
  refine build_window h.yes h.no h.state ?_
  intro i j hj a
  refine mux4 _ (hd i) h.no _ ?_
  intro d
  have hj' : block (2*w) (offset w d+j) := by
    have := off_range w d
    unfold block at *
    omega
  refine ⟨_,h.data i _ hj' a,fun x hx => ?_⟩
  simp only [anchor,hx,add_assoc]

lemma expand (m : Machine I Q Γ) {t : ℕ} (ht : t ≤ w)
    (hn : Near w b c) (h : Window (2*w) b c L)
    (hd : ∀ i d, (fun x => chooseBlock w b c x i = d) ∈ L)
    (hs : Window w (anchor w b c) (fun x => run m t (c x)) L) :
    ∃ M, Adds L M (8*rows I Γ*(2*w)) ∧ Window (2*w) b (fun x => run m t (c x)) M := by
  refine build_window h.yes h.no hs.state ?_
  intro i j hj a
  refine mux4 _ (hd i) h.no _ ?_
  intro d
  by_cases hv : block w (j - offset w d)
  · refine ⟨_,hs.data i _ hv a,fun x hx => ?_⟩
    rw [show anchor w b c x i + (j - offset w d) = b x i + j by unfold anchor;rw [hx];ring]
  · refine ⟨_,h.data i _ hj a,fun x hx => ?_⟩
    have hc := near_anchor hn x i
    unfold anchor at hc
    rw [hx] at hc
    unfold block at hv
    have hh : b x i+j < (c x).head i-t ∨ (c x).head i+t < b x i+j := by omega
    cases a with
    | none =>
      have := drift m t (c x) i
      simp only [cell]
      omega
    | some a => simp only [cell,quiet m t (c x) i _ hh]

end TensorLimits.Machine
