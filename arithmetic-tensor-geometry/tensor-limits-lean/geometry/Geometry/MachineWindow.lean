import Geometry.MachineBase
import Geometry.MachineCircuits
import Mathlib.Data.Fintype.Option

/-! # Localized access to a moving tape

A run of w steps that starts in a central block of w cells uses just
three blocks. A half-length run may choose any of four central blocks.
The choice is made separately on each tape, based on its current head.
-/
noncomputable section
namespace TensorLimits.Machine
open scoped Classical
variable {I Q Γ X : Type}

lemma const_mem {L : Set (X → Prop)} (ht : (fun _ => True) ∈ L) (hz : (fun _ => False) ∈ L)
    (p : Prop) : (fun _ => p) ∈ L := by
  by_cases hp : p
  · simpa [hp] using ht
  · simpa [hp] using hz

lemma run_add (m : Machine I Q Γ) (s t : ℕ) (c : Config I Q Γ) :
    run m (s+t) c = run m t (run m s c) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ,run,ih,run]

lemma drift (m : Machine I Q Γ) (t : ℕ) (c : Config I Q Γ) (i : I) :
    c.head i - t ≤ (run m t c).head i ∧ (run m t c).head i ≤ c.head i + t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have h := m.bounded (run m t c).state (read (run m t c)) i
    simp only [run,step]
    omega

lemma quiet (m : Machine I Q Γ) (t : ℕ) (c : Config I Q Γ) (i : I) (j : ℤ)
    (h : j < c.head i - t ∨ c.head i + t < j) : (run m t c).tape i j = c.tape i j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have := drift m t c i
    simp only [run,step,if_neg (by omega : j ≠ (run m t c).head i)]
    exact ih (by omega)

def cell (c : Config I Q Γ) (i : I) (j : ℤ) : Option Γ → Prop
  | none => c.head i = j
  | some a => c.tape i j = a

def block (w : ℕ) (j : ℤ) : Prop := -(w:ℤ) ≤ j ∧ j < 2*w

def centre (w : ℕ) (b : X → I → ℤ) (c : X → Config I Q Γ) :=
  ∀ x i, b x i ≤ (c x).head i ∧ (c x).head i < b x i + w

structure Window (w : ℕ) (b : X → I → ℤ) (c : X → Config I Q Γ)
    (L : Set (X → Prop)) : Prop where
  yes : (fun _ => True) ∈ L
  no : (fun _ => False) ∈ L
  state : ∀ a, (fun x => (c x).state = a) ∈ L
  data : ∀ i j, block w j → ∀ a, (fun x => cell (c x) i (b x i+j) a) ∈ L

def offset (w : ℕ) (d : Fin 4) : ℤ := ((d.val:ℤ)-1)*w

lemma off_range (w : ℕ) (d : Fin 4) :
    offset w d = -w ∨ offset w d = 0 ∨ offset w d = w ∨ offset w d = 2*w := by
  unfold offset
  have : (d.val:ℤ)-1 = -1 ∨ (d.val:ℤ)-1 = 0 ∨ (d.val:ℤ)-1 = 1 ∨ (d.val:ℤ)-1 = 2 := by omega
  rcases this with h|h|h|h <;> simp [h]

def sector (w : ℕ) (j : ℤ) : Fin 4 :=
  if j < 0 then 0 else if j < w then 1 else if j < 2*w then 2 else 3

lemma sector_spec (w : ℕ) (j : ℤ) (hl : -(w:ℤ) ≤ j) (hu : j < 3*w) :
    offset w (sector w j) ≤ j ∧ j < offset w (sector w j)+w := by
  unfold sector
  split_ifs <;> norm_num [offset] <;> omega

lemma block_fin (w : ℕ) (j : ℤ) (h : block w j) :
    ∃ k : Fin (3*w), (k.val:ℤ)-w = j := by
  unfold block at h
  exact ⟨⟨(j+w).toNat,by omega⟩,by simp;omega⟩

variable [Fintype I] [Fintype Γ] {L M : Set (X → Prop)}
    {w : ℕ} {b : X → I → ℤ} {c : X → Config I Q Γ}

def rows (I Γ : Type) [Fintype I] [Fintype Γ] :=
  3 * Fintype.card I * Fintype.card (Option Γ)

lemma build_window {r : ℕ} (ht : (fun _ => True) ∈ L) (hz : (fun _ => False) ∈ L)
    (hs : ∀ a, (fun x => (c x).state = a) ∈ L)
    (h : ∀ i j, block w j → ∀ a, ∃ M, Adds L M r ∧
      (fun x => cell (c x) i (b x i+j) a) ∈ M) :
    ∃ M, Adds L M (r*rows I Γ*w) ∧ Window w b c M := by
  let f := fun p : I × Fin (3*w) × Option Γ =>
    fun x => cell (c x) p.1 (b x p.1+((p.2.1.val:ℤ)-w)) p.2.2
  obtain ⟨M,hm,hf⟩ := batch f (L:=L) (r:=r)
    (fun p => h _ _ (by unfold block;omega) _)
  refine ⟨M,hm.mono (by simp [rows];exact le_of_eq (by ring)),hm.sub ht,hm.sub hz,
    fun a => hm.sub (hs a),?_⟩
  intro i j hj a
  obtain ⟨k,hk⟩ := block_fin w j hj
  rw [←hk]
  exact hf (i,k,a)
end TensorLimits.Machine
