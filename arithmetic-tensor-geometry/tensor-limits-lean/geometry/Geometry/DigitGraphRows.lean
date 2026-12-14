import Geometry.DigitGraph
import TensorLimits.Construction

/-! One unbounded fan-in vertex suffices to read every digit slot.
Its summands are indexed by pairs (row, column). Every column of a row
uses the same leaf, with a fixed coefficient depending on the column. -/
namespace TensorLimits.DigitGraph
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount TensorLimits.Precision
open TensorLimits.Rounding
open Finset
open scoped Classical
noncomputable section

variable {D R C b r h : ℕ} {w : ℤ} {K : ℚ}

abbrev Edge (R C : ℕ) := Fin R × Fin C

def graph (m : Edge R C → ℤ) : Graph (Fin (R+1)) (Edge R C) (Fin R) where
  root := Fin.last R
  leaf i := i.castSucc
  src _ := Fin.last R
  kids e := [e.1.castSucc]
  coeff := m
  arity := by intro e; simp

def dag (m : Edge R C → ℤ) : DAG (graph m) where
  vars := univ.toList
  edges := univ.toList
  all_vars := by simp
  all_edges := by simp
  rank v := v.val
  decreases := by
    intro e v hv
    simp only [graph,List.mem_singleton] at hv
    subst v
    exact e.1.isLt
  exclusive := by
    rintro (e|i) j hij
    · have hh := congrArg Fin.val hij
      simp [node,graph] at hh
      omega
    · have hh := congrArg Fin.val hij
      simp [node,graph] at hh
      exact congrArg Sum.inr (Fin.ext hh)

lemma filtered_sum {α β : Type} (f : β → ℚ) (φ : α → β) (p : β → Bool)
    (l : List α) (hl : l.Nodup) :
    Depth.sum f ((l.map φ).filter p) = ∑ i ∈ l.toFinset, if p (φ i) then f (φ i) else 0 := by
  induction l with
  | nil => simp [Depth.sum]
  | cons a l ih =>
    obtain ⟨hh,hn⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hh)]
    rw [List.map_cons,List.filter_cons]
    split <;> simp_all [Depth.sum]

theorem step_eval (m : Edge R C → ℤ) (k : Edge R C → ℚ) (x : Fin R → ℚ)
    (f : Fin (R+1) → ℚ) (v : Fin (R+1)) :
    step (dag m) k x f v = (∑ i : Fin R, if i.castSucc = v then x i else 0) +
      ∑ e : Edge R C, if Fin.last R = v then k e * 2^(m e) * f e.1.castSucc else 0 := by
  unfold step choices
  simp only [dag]
  rw [List.filter_append,Depth.sum_append,filtered_sum _ _ _ _ (Finset.nodup_toList _),
    filtered_sum _ _ _ _ (Finset.nodup_toList _)]
  simp [atomValue,children,node,graph,product]

theorem root_eval (m : Edge R C → ℤ) (k : Edge R C → ℚ) (x : Fin R → ℚ)
    (f : Fin (R+1) → ℚ) (hf : Circuit (dag m) k x f) :
    f (Fin.last R) = ∑ e, k e * 2^(m e) * x e.1 := by
  have hne (i : Fin R) : i.castSucc ≠ Fin.last R := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hl (i : Fin R) : f i.castSucc = x i := by
    rw [hf i.castSucc,step_eval]
    simp [Ne.symm (hne i)]
  rw [hf (Fin.last R),step_eval]
  simp [hne,hl]

theorem formal_term (m : Edge R C → ℤ) (s : Tree (Edge R C) (Fin R))
    (hs : Good (graph m) (graph m).root s) :
    ∃ e : Edge R C, s = [.inl e,.inr e.1] := by
  generalize hv : (graph m).root = v at hs
  cases hs with
  | input i =>
    have hh := congrArg Fin.val hv
    simp [graph] at hh
    omega
  | const e he => simp [graph] at he
  | unary e he h =>
    simp only [graph,List.cons.injEq,and_true] at he
    subst_vars
    exact ⟨e, by rw [(dag m).leaf_only e.1 _ h]⟩
  | binary e he _ _ => simp [graph] at he

theorem grid_depth (m : Edge R C → ℤ) (k : Edge R C → ℚ) (x : Fin R → ℚ)
    (hg : ∀ e, Grid r (k e * 2^(m e) * x e.1)) : AtDepth (graph m) k x r := by
  intro s hs n hn
  obtain ⟨e,rfl⟩ := formal_term m s hs
  change Valuation (k e * 2^(m e) * (x e.1 * 1)) n at hn
  rw [mul_one] at hn
  apply Construction.valuation_bound (d:=r) hn
  obtain ⟨z,hz⟩ := hg e
  rw [hz]
  exact Local.int z

end
end TensorLimits.DigitGraph
