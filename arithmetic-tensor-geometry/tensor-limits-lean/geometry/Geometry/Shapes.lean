import Geometry.FixedGraph
import Geometry.Profiles

/-! Binary arithmetic circuit shapes for the counting step of Theorem 9.5.
Operations 0, 1 and 2 are addition, subtraction and multiplication.
Each operand is a new parameter, a named input or an earlier gate.
The last gate is the root. Each parameter occurrence has its own slot. -/
noncomputable section
namespace TensorLimits.Shapes
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount
open Finset
open scoped Classical

abbrev Input (n : ℕ) := Fin n → Bool
abbrev Port (s : ℕ) := Fin s × Bool
abbrev Shape (n s : ℕ) := Fin s → Fin 3 × (Bool → Option (Fin n ⊕ Fin s))

variable {n s : ℕ}

def index (i : Port s) := 2*i.1.val + i.2.toNat

theorem index_lt (i : Port s) : index i < 2*s := by
  rcases i with ⟨i,b⟩
  cases b <;> simp [index]; omega

theorem index_inj : Function.Injective (index (s:=s)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [index] at h ⊢ <;> omega

abbrev Edge (C : Shape n s) :=
  Port s ⊕ {i : Port s // (C i.1).1 ≠ 2 ∨ i.2 = false}

def gate (i : Fin s) : Fin (5*s) := ⟨i.val,by omega⟩
def inputSlot (i : Port s) : Fin (5*s) := ⟨s + index i,by have := index_lt i; omega⟩
def param (i : Port s) : Fin (5*s) := ⟨3*s + index i,by have := index_lt i; omega⟩

def operand (C : Shape n s) (i : Port s) : Fin (5*s) :=
  match (C i.1).2 i.2 with
  | none => param i
  | some (.inl _) => inputSlot i
  | some (.inr j) => gate j

def graph (C : Shape n s) (hs : 0 < s) : Graph (Fin (5*s)) (Edge C) (Port s) where
  root := gate ⟨s-1,by omega⟩
  leaf := param
  src := Sum.elim inputSlot (fun i => gate i.val.1)
  kids := Sum.elim (fun _ => []) fun i =>
    if (C i.val.1).1 = 2 then
      [operand C (i.val.1,false),operand C (i.val.1,true)]
    else [operand C i.val]
  coeff := fun _ => 0
  arity := by
    intro e
    cases e <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · simp
    · split <;> simp

def height (s : ℕ) (v : Fin (5*s)) := if v.val < s then v.val+1 else 0

def Legal (C : Shape n s) (hs : 0 < s) :=
  ∀ e v, v ∈ (graph C hs).kids e → height s v < height s ((graph C hs).src e)

def dag (C : Shape n s) (hs : 0 < s) (h : Legal C hs) : DAG (graph C hs) where
  vars := univ.toList
  edges := univ.toList
  all_vars := by simp
  all_edges := by simp
  rank := height s
  decreases := h
  exclusive := by
    rintro (e | j) i hi
    · cases e with
      | inl p =>
        have hh := congrArg Fin.val hi
        have := index_lt p
        simp [node,graph,inputSlot,param] at hh
        omega
      | inr p =>
        have hh := congrArg Fin.val hi
        simp [node,graph,gate,param] at hh
        omega
    · have hh := congrArg Fin.val hi
      simp [node,graph,param] at hh
      exact congrArg Sum.inr (index_inj hh)

def coeff (C : Shape n s) : Edge C → ℚ
  | .inl _ => 1
  | .inr i => if (C i.val.1).1 = 1 ∧ i.val.2 = true then -1 else 1

theorem odd_coeff (C : Shape n s) (e : Edge C) : Valuation (coeff C e) 0 := by
  have hp : Valuation 1 0 := ⟨0,Local.zero,by norm_num⟩
  have hm : Valuation (-1) 0 := ⟨-1,by simpa using Local.int (-1),by norm_num⟩
  cases e with
  | inl _ => exact hp
  | inr i => rw [coeff]; split <;> assumption

def mask (C : Shape n s) (x : Input n) : Edge C → Bool
  | .inr _ => true
  | .inl i => match (C i.1).2 i.2 with
    | some (.inl j) => x j
    | _ => false

def outputs (C : Shape n s) (hs : 0 < s) (r : ℕ) : Set (Input n → Bool) :=
  if h : Legal C hs then family (dag C hs h) (coeff C) (mask C) r else ∅

def classAt (n s r : ℕ) : Set (Input n → Bool) :=
  if hs : 0 < s then {F | ∃ C : Shape n s, F ∈ outputs C hs r} else ∅

theorem class_mono (n s : ℕ) {r v : ℕ} (h : r ≤ v) : classAt n s r ⊆ classAt n s v := by
  unfold classAt
  split
  · rintro F ⟨C,hF⟩
    refine ⟨C,?_⟩
    unfold outputs at *
    split at hF
    · rename_i hl
      rw [dif_pos hl]
      obtain ⟨x,hx,he⟩ := hF
      refine ⟨x,?_,he⟩
      intro a ha t ht
      exact le_trans (by omega) (hx a ha t ht)
    · contradiction
  · exact Set.Subset.rfl

theorem shape_count (n s : ℕ) (hn : 2 ≤ n) (hs : s ≤ 2^n) :
    Fintype.card (Shape n s) ≤ 2^(5*n*s) := by
  classical
  have he : n+s+1 ≤ 2^(n+1) := by
    rw [pow_succ]
    have h : n < 2^n := Nat.lt_two_pow_self
    omega
  have hp : 3*(n+s+1)^2 ≤ 2^(5*n) := by
    calc
      _ ≤ 2^2*(2^(n+1))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left he _)
      _ = 2^(2+(n+1)*2) := by rw [← pow_mul,← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Shape,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_option,Fintype.card_bool]
  rw [pow_mul 2 (5*n)]
  exact Nat.pow_le_pow_left hp _

theorem outputs_bound (C : Shape n s) (hs : 0 < s) (r : ℕ) :
    (outputs C hs r).ncard ≤ 2^(600*s*min s (2+r).log2) := by
  unfold outputs
  split
  · rename_i h
    refine le_trans (corollary_9_6_upper (dag C hs h) (coeff C) (odd_coeff C) (mask C) r) ?_
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans (min_le_right _ _)
    have hb : min (5*s) (2+r).log2 ≤ 5 * min s (2+r).log2 := by omega
    exact (Nat.mul_le_mul_left (24*(5*s)) hb).trans (by ring_nf; exact le_rfl)
  · simp

theorem count (n s r : ℕ) (hn : 2 ≤ n) (hs : s ≤ 2^n) :
    (classAt n s r).ncard ≤ 2^(600*s*(n + min s (2+r).log2)) := by
  unfold classAt
  split
  · rename_i hp
    have hh := Products.union_bound (2^(600*s*min s (2+r).log2)) univ
      (fun C : Shape n s => outputs C hp r) (fun C _ => outputs_bound C hp r)
    simp only [mem_univ,true_and,card_univ] at hh
    apply le_trans hh
    apply le_trans (Nat.mul_le_mul_right _ (shape_count n s hn hs))
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_add, mul_right_comm 5 n]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) le_rfl
  · simp

end TensorLimits.Shapes
