import Geometry.Typical
import TensorLimits.Construction

/-! Recovering ordinary gate semantics and unmasked term semantics
from the expansion DAG used in the shape count. -/
namespace TensorLimits.Shapes
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount
open scoped Classical
open Finset
noncomputable section

variable {n s : ℕ}

lemma input_inj : Function.Injective (@inputSlot s) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [inputSlot,Nat.add_right_inj] at e
  exact index_inj e

lemma param_inj : Function.Injective (@param s) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [param,Nat.add_right_inj] at e
  exact index_inj e

lemma gate_inj : Function.Injective (@gate s) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val (5*s)) h)

lemma param_ne_input (i j : Port s) : param i ≠ inputSlot j := by
  intro he
  have h := congrArg Fin.val he
  simp only [param,inputSlot] at h
  have := index_lt j
  omega

lemma param_ne_gate (i : Port s) (j : Fin s) : param i ≠ gate j := by
  intro he
  have h := congrArg Fin.val he
  simp only [param,gate] at h
  omega

lemma input_ne_gate (i : Port s) (j : Fin s) : inputSlot i ≠ gate j := by
  intro he
  have h := congrArg Fin.val he
  simp only [inputSlot,gate] at h
  omega

variable {C : Shape n s} {hs : 0 < s} {h : Legal C hs}
  {θ : Port s → ℚ} {f : Fin (5*s) → ℚ} {x : Input n}

abbrev GatePort (C : Shape n s) := {i : Port s // (C i.1).1 ≠ 2 ∨ i.2 = false}

def out (C : Shape n s) (f : Fin (5*s) → ℚ) (i : Port s) : ℚ :=
  (if (C i.1).1 = 1 ∧ i.2 = true then -1 else 1 : ℚ) *
    (if (C i.1).1 = 2 then f (operand C (i.1,false))*f (operand C (i.1,true))
      else f (operand C i))


lemma filterSum {α β : Type} (l : List α) (g : α → β) (p : β → Bool) (k : β → ℚ) :
    Depth.sum k ((l.map g).filter p) =
      (l.map (fun i => if p (g i) then k (g i) else 0)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases hp : p (g i) <;> simp [hp,Depth.sum,ih]

lemma univSum {α β : Type} [Fintype α] (g : α → β) (p : β → Bool) (k : β → ℚ) :
    Depth.sum k (((univ : Finset α).toList.map g).filter p) =
      ∑ i, if p (g i) then k (g i) else 0 := by
  rw [filterSum,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

lemma step_formula (hf : Circuit (dag C hs h) (masked (coeff C) (mask C) x) θ f)
    (v : Fin (5*s)) :
    f v = (∑ i, if param i = v then θ i else 0) +
    ((∑ i, if inputSlot i = v then (if mask C x (.inl i) then (1:ℚ) else 0) else 0) +
      ∑ i : GatePort C, if gate i.val.1 = v then out C f i.val else 0) := by
  rw [hf v,step,choices,List.filter_append,Depth.sum_append]
  simp only [dag]
  rw [univSum,univSum,Fintype.sum_sum_type]
  simp only [atomValue,children,node,graph,Sum.elim_inl,Sum.elim_inr,
    zpow_zero,product,mul_one,decide_eq_true_eq]
  congr 1
  apply congrArg₂ (· + ·)
  · simp [masked,coeff]
  · apply sum_congr rfl
    intro i _
    simp [masked,mask,coeff,out,apply_ite (Depth.product f),product]

lemma atInput (hf : Circuit (dag C hs h) (masked (coeff C) (mask C) x) θ f)
    (i : Port s) : f (inputSlot i) = if mask C x (.inl i) then (1:ℚ) else 0 := by
  rw [step_formula hf]
  simp [param_ne_input,input_inj.eq_iff,fun j => (input_ne_gate i j).symm]

lemma atParam (hf : Circuit (dag C hs h) (masked (coeff C) (mask C) x) θ f)
    (i : Port s) : f (param i) = θ i := by
  rw [step_formula hf]
  simp [param_inj.eq_iff,fun j => (param_ne_input i j).symm,fun j => (param_ne_gate i j).symm]

def operate (op : Fin 3) (a b : ℚ) : ℚ :=
  if op = 2 then a*b else if op = 1 then a-b else a+b

lemma atGate (hf : Circuit (dag C hs h) (masked (coeff C) (mask C) x) θ f)
    (i : Fin s) : f (gate i) =
      operate (C i).1 (f (operand C (i,false))) (f (operand C (i,true))) := by
  rw [step_formula hf]
  simp only [param_ne_gate,input_ne_gate,if_false,sum_const_zero,zero_add]
  let pred := fun j : Port s => (C j.1).1 ≠ 2 ∨ j.2 = false
  let val := fun j : Port s => if gate j.1 = gate i then out C f j else 0
  change (∑ j : {j // pred j}, val j.val) = _
  rw [← Finset.sum_subtype (univ.filter pred) (by intros; simp) val,
    sum_filter,Fintype.sum_prod_type,sum_eq_single i]
  · simp only [Fintype.sum_bool,val,ite_true,out,operate]
    by_cases he : (C i).1 = 2
    · simp [he]
    by_cases ha : (C i).1 = 1
    · simp [ha]; ring
    · simp [he,ha,add_comm]
  · intro j _ hj
    simp [val,gate_inj.eq_iff,hj]
  · simp


variable {A : Fin s → ℚ → Prop} {q : ℚ}

/-- Judgements on vertices for the formal products, ignoring masks. -/
def Valid (θ : Port s → ℚ) (A : Fin s → ℚ → Prop) (v : Fin (5*s)) (q : ℚ) :=
  (∀ i, v = param i → q = θ i) ∧ (∀ i, v = inputSlot i → q = 1) ∧
  ∀ i, v = gate i → A i q

lemma valid_gate (θ : Port s → ℚ) (i : Fin s) (ha : A i q) :
    Valid θ A (gate i) q := by
  refine ⟨fun j h => (param_ne_gate j i h.symm).elim,
    fun j h => (input_ne_gate j i h.symm).elim,fun j h => ?_⟩
  rwa [← gate_inj h]

def PortValid (C : Shape n s) (θ : Port s → ℚ) (A : Fin s → ℚ → Prop)
    (i : Port s) (q : ℚ) : Prop :=
  match (C i.1).2 i.2 with
  | none => q = θ i
  | some (.inl _) => q = 1
  | some (.inr j) => A j q

lemma valid_operand (i : Port s) (ha : Valid θ A (operand C i) q) :
    PortValid C θ A i q := by
  unfold PortValid
  unfold operand at ha
  split at ha <;> rename_i he
  · rw [he]; exact ha.1 i rfl
  · rw [he]; exact ha.2.1 i rfl
  · rw [he]; exact ha.2.2 _ rfl

theorem term_valid (C : Shape n s) (hs : 0 < s) (θ : Port s → ℚ) (A : Fin s → ℚ → Prop)
    (hu : ∀ i : Port s, (C i.1).1 ≠ 2 → ∀ a, PortValid C θ A i a →
      A i.1 (if (C i.1).1 = 1 ∧ i.2 = true then -a else a))
    (hm : ∀ i : Fin s, (C i).1 = 2 → ∀ a b, PortValid C θ A (i,false) a →
      PortValid C θ A (i,true) b → A i (a*b))
    {v : Fin (5*s)} {t : Tree (Edge C) (Port s)} (hg : Good (graph C hs) v t) :
    Valid θ A v (product (atomValue (graph C hs) (coeff C) θ) t) := by
  induction hg with
  | input i =>
    simp only [product,atomValue,mul_one]
    refine ⟨fun j he => congrArg θ (param_inj he),fun j he =>
      (param_ne_input i j he).elim,fun j he => (param_ne_gate i j he).elim⟩
  | const e he =>
    cases e with
    | inl i =>
      simp only [product,atomValue,coeff,graph,zpow_zero,one_mul,Sum.elim_inl]
      exact ⟨fun j he => (param_ne_input j i he.symm).elim,fun _ _ => rfl,
        fun j he => (input_ne_gate i j he).elim⟩
    | inr i =>
      simp only [graph,Sum.elim_inr] at he
      split at he <;> simp at he
  | @unary e v t he _ ih =>
    cases e with
    | inl i => simp [graph] at he
    | inr i =>
      simp only [graph,Sum.elim_inr] at he
      split at he
      · simp at he
      rename_i hne
      simp only [List.cons.injEq,and_true] at he
      subst v
      have hu' := hu i.val hne _ (valid_operand _ ih)
      apply valid_gate
      rw [product,atomValue,coeff]
      change A _ ((_ * (2:ℚ)^(0:ℤ)) * _)
      rw [zpow_zero,mul_one,ite_mul,neg_one_mul,one_mul]
      exact hu'
  | @binary e v w l r he _ _ il ir =>
    cases e with
    | inl i => simp [graph] at he
    | inr i =>
      simp only [graph,Sum.elim_inr] at he
      split at he
      · rename_i hb
        simp only [List.cons.injEq,and_true] at he
        obtain ⟨rfl,rfl⟩ := he
        have hm' := hm i.val.1 hb _ _ (valid_operand _ il) (valid_operand _ ir)
        apply valid_gate
        rw [product,product_append,atomValue,coeff]
        change A _ ((_ * (2:ℚ)^(0:ℤ)) * _)
        rw [if_neg (by simp [hb]),zpow_zero,one_mul,one_mul]
        exact hm'
      · simp at he

end
end TensorLimits.Shapes
