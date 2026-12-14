import Geometry.MachineRecursion
import Geometry.MachineLeaf

/-! # A Boolean circuit of size O(t log t) for any fixed multitape machine

The bisection argument does not assume a pre-existing machine simulation.
Round up to the next dyadic window, run two half-length simulations
per recursion level and read the final control state.
-/
noncomputable section
namespace TensorLimits.Machine
open scoped Classical

variable {I Q Γ X : Type}

lemma initial_window (c : X → Config I Q Γ) (w : ℕ) (L : Set (X → Prop))
    (hy : (fun _ => True) ∈ L) (hn : (fun _ => False) ∈ L)
    (hh : ∀ x i, (c x).head i = 0) (hs : ∀ x y, (c x).state = (c y).state)
    (hd : ∀ i j a, (fun x => (c x).tape i j = a) ∈ L) :
    Window w (fun _ _ => 0) c L := by
  refine ⟨hy,hn,?_,?_⟩
  · intro a
    have he : (fun x => (c x).state = a) = fun _ : X => ∃ y, (c y).state = a := by
      funext x
      exact propext ⟨fun h => ⟨x,h⟩,fun ⟨y,h⟩ => (hs x y).trans h⟩
    rw [he]
    exact const_mem hy hn _
  · intro i j _ a
    cases a with
    | none =>
      simp only [cell,hh,zero_add]
      exact const_mem hy hn _
    | some a => simpa only [cell,zero_add] using hd i j a

lemma cost_bound (R A B t : ℕ) (ht : 1 ≤ t) :
    (R+A*(t.log2+1))*2^(t.log2+1)+B ≤
      (2*(R+A)+B)*t*(t.log2+1) := by
  have h1 : R+A*(t.log2+1) ≤ (R+A)*(t.log2+1) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  have h2 : 2^(t.log2+1) ≤ t*2 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
  have h3 := Nat.le_mul_of_pos_right B (show 0 < t*(t.log2+1) by positivity)
  exact (Nat.add_le_add (Nat.mul_le_mul h1 h2) h3).trans (le_of_eq (by ring))

theorem simulation [Fintype I] [Fintype Q] [Fintype Γ] (m : Machine I Q Γ) :
    ∃ C : ℕ, ∀ {X : Type} (c : X → Config I Q Γ) (t : ℕ), 1 ≤ t → ∀ L : Set (X → Prop),
      (fun _ => True) ∈ L → (fun _ => False) ∈ L → (∀ x i, (c x).head i = 0) →
      (∀ x y, (c x).state = (c y).state) →
      (∀ i j a, (fun x => (c x).tape i j = a) ∈ L) →
      ∃ M, Adds L M (C*t*(t.log2+1)) ∧ (fun x => signal m t (c x)) ∈ M := by
  obtain ⟨R,hR⟩ := leaf m
  have h1 : LocalRun m 1 R := by
    intro Y b c L t ht hc hl
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact ⟨L,(Adds.refl _).mono (Nat.zero_le _),hl⟩
    · exact hR b c L hc hl
  refine ⟨2*(R+routing I Γ)+2*Fintype.card Q,?_⟩
  intro Y c t ht L hy hn hh hs hd
  let w := 2^(t.log2+1)
  have hw : t ≤ w := (Nat.lt_log2_self (n:=t)).le
  have hc : centre w (fun _ _ => 0) c := by intro x i;dsimp only;rw [hh];omega
  obtain ⟨A,ha,hA⟩ := dyadic h1 (t.log2+1) Y _ _ L t hw hc
    (initial_window c w L hy hn hh hs hd)
  obtain ⟨M,hm,hM⟩ := combine (fun a x => (run m t (c x)).state = a)
    (fun a (_ : Y) => m.answer a = true) hA.state (fun a => const_mem hA.yes hA.no _) hA.no
  exact ⟨M,(ha.trans hm).mono (cost_bound _ _ _ _ ht),by simpa [signal] using hM⟩

end TensorLimits.Machine
