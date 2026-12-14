import Geometry.RegisterSemantics
import TensorLimits.RegisterInputs

/-! Compilation into precisely the shape class counted in Theorem 9.5.
Static wiring, value preservation and conservation of formal depth are
separate properties. No bounds on the representation of constants are used. -/
namespace TensorLimits.Registers
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount TensorLimits.Shapes
open TensorLimits.Construction TensorLimits.Division
open scoped Classical
noncomputable section

variable {n : ℕ} {B : Bank} {p : List Step} {hs : 0 < p.length}

lemma operand_lt (ha : B.a+B.b = n) (hc : Code p) (i : Fin p.length) (b : Bool) :
    height p.length (operand (circ ha p) (i,b)) < height p.length (Shapes.gate i) := by
  unfold operand
  simp only [circ,wire]
  by_cases he : ref (ops p i) b % 2 = 0
  · rw [if_pos he]
    cases ht : name ha (ref (ops p i) b) <;>
      simp [height,Shapes.gate,i.isLt,inputSlot,param]
    all_goals split <;> omega
  · obtain ⟨hp,_⟩ := prev (all_available hc i b) he
    rw [if_neg he,dif_pos (hp.trans i.isLt)]
    simp [height,Shapes.gate,i.isLt,hp.trans i.isLt,hp]

theorem legal (ha : B.a+B.b = n) (hc : Code p) (hs : 0 < p.length) :
    Shapes.Legal (circ ha p) hs := by
  rintro (i | i) v hv
  · simp [graph] at hv
  · simp only [graph,Sum.elim_inr] at hv ⊢
    split at hv
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl <;> exact operand_lt ha hc _ _
    · rw [List.mem_singleton] at hv
      subst v
      exact operand_lt ha hc _ _

lemma operate_code (o : Op) (h : o ≠ .div) (a b : ℚ) :
    operate (opCode o) a b = o.eval a b := by
  cases o <;> first | exact (h rfl).elim | rfl

section
variable (ha : B.a+B.b = n) (hc : Code p) (y : ℕ) {h : Shapes.Legal (circ ha p) hs}
  {f : Fin (5*p.length) → ℚ}
  (hf : Circuit (dag (circ ha p) hs h)
    (masked (coeff (circ ha p)) (mask (circ ha p)) (decode n y)) (constant B p) f)
include hc hf

lemma circuit_operand (i : Fin p.length)
    (ih : ∀ j : Fin p.length, j.val < i.val →
      f (Shapes.gate j) = run p (init B y) (slot j.val)) (b : Bool) :
    f (operand (circ ha p) (i,b)) = run p (init B y) (ref (ops p i) b) := by
  unfold operand
  simp only [circ,wire]
  by_cases he : ref (ops p i) b % 2 = 0
  · rw [if_pos he,(source p hc _ he).1 B y,name_input ha y]
    cases ht : name ha (ref (ops p i) b) with
    | none => exact atParam hf (i,b)
    | some j =>
      change f (inputSlot (i,b)) = _
      rw [atInput hf]
      simp [mask,circ,wire,he,ht]
  · obtain ⟨hp,hslot⟩ := prev (all_available hc i b) he
    rw [if_neg he,dif_pos (hp.trans i.isLt)]
    have hprev := ih ⟨_,hp.trans i.isLt⟩ hp
    simp only [hslot] at hprev
    exact hprev

theorem circuit_run (i : Fin p.length) :
    f (Shapes.gate i) = run p (init B y) (slot i.val) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hflow : flow p i.val (ops p i) := flow_all hc i.val i.isLt
    rw [atGate hf i,circuit_operand ha hc y hf i ih false,
      circuit_operand ha hc y hf i ih true,hflow.2.2.2.1]
    exact operate_code _ hflow.2.2.1 _ _
end


lemma expanded_unary (o : Op) (ho : o ≠ .div) (h : opCode o ≠ 2) (b : Bool)
    (l r : List ℚ) (a : ℚ) (ha : a ∈ if b then r else l) :
    (if opCode o = 1 ∧ b = true then -a else a) ∈ expandOp o l r := by
  cases o with
  | div => exact (ho rfl).elim
  | mul => exact (h rfl).elim
  | add =>
    cases b
    · exact List.mem_append.mpr (.inl ha)
    · exact List.mem_append.mpr (.inr ha)
  | sub =>
    cases b
    · exact List.mem_append.mpr (.inl ha)
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))

lemma expanded_mul (o : Op) (h : opCode o = 2) (l r : List ℚ)
    (a b : ℚ) (ha : a ∈ l) (hb : b ∈ r) : a*b ∈ expandOp o l r := by
  have he : o = .mul := by cases o <;> first | rfl | contradiction
  subst o
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

def expands (B : Bank) (p : List Step) (i : Fin p.length) (q : ℚ) :=
  q ∈ expandReg p (unmasked B) (slot i.val)

lemma formal_operand (ha : B.a+B.b = n) (hc : Code p) (i : Fin p.length) (b : Bool)
    {q : ℚ} (hq : PortValid (circ ha p) (constant B p) (expands B p) (i,b) q) :
    q ∈ expandReg p (unmasked B) (ref (ops p i) b) := by
  simp only [PortValid,circ,wire] at hq
  by_cases he : ref (ops p i) b % 2 = 0
  · rw [if_pos he] at hq
    rw [input_exp hc _ he,List.mem_singleton]
    cases ht : name ha (ref (ops p i) b) with
    | none =>
      rw [ht] at hq
      exact hq
    | some j =>
      rw [ht] at hq
      rw [name_open ha _ ht]
      exact hq
  · obtain ⟨hp,hslot⟩ := prev (all_available hc i b) he
    rw [if_neg he,dif_pos (hp.trans i.isLt)] at hq
    change q ∈ expandReg p (unmasked B) (slot (ref (ops p i) b / 2)) at hq
    rwa [hslot] at hq

theorem formal_depth (ha : B.a+B.b = n) (hc : Code p) (hs : 0 < p.length) (r : ℕ)
    (hdepth : ∀ t ∈ expandReg p (unmasked B) (slot (p.length-1)), ∀ j,
      Valuation t j → -(r : ℤ) ≤ j) :
    AtDepth (graph (circ ha p) hs) (coeff (circ ha p)) (constant B p) r := by
  intro t ht j hj
  apply hdepth _ _ j hj
  have hu : ∀ i : Port p.length, (circ ha p i.1).1 ≠ 2 → ∀ a,
      PortValid (circ ha p) (constant B p) (expands B p) i a →
      expands B p i.1 (if (circ ha p i.1).1 = 1 ∧ i.2 = true then -a else a) := by
    rintro ⟨i,b⟩ h a hq
    have hflow : flow p i.val (ops p i) := flow_all hc i.val i.isLt
    have hm := formal_operand ha hc i b hq
    unfold expands
    rw [hflow.2.2.2.2]
    apply expanded_unary _ hflow.2.2.1 h b
    cases b <;> exact hm
  have hm : ∀ i : Fin p.length, (circ ha p i).1 = 2 → ∀ a b,
      PortValid (circ ha p) (constant B p) (expands B p) (i,false) a →
      PortValid (circ ha p) (constant B p) (expands B p) (i,true) b →
      expands B p i (a*b) := by
    intro i h a b hl hr
    have hflow : flow p i.val (ops p i) := flow_all hc i.val i.isLt
    unfold expands
    rw [hflow.2.2.2.2]
    exact expanded_mul _ h _ _ a b (formal_operand ha hc i false hl) (formal_operand ha hc i true hr)
  have hv := term_valid (circ ha p) hs (constant B p) (expands B p) hu hm ht
  exact hv.2.2 ⟨p.length-1,by omega⟩ rfl


theorem decode_bijective (n : ℕ) :
    Function.Bijective (fun i : Fin (2^n) => decode n i.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · exact congrFun h ⟨j,hj⟩
  · have hle : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hle),
      Nat.testBit_lt_two_pow (y.isLt.trans_le hle)]

/-- An output in the last arithmetic register, with a bound for every
unmasked term, is an output of the counted shape of exactly this size. -/
theorem transfer (ha : B.a+B.b = n) (hc : Code p) (hs : 0 < p.length) (r : ℕ)
    (T : Input n → Bool)
    (hd : ∀ t ∈ expandReg p (unmasked B) (slot (p.length-1)), ∀ j,
      Valuation t j → -(r : ℤ) ≤ j)
    (ho : ∀ x, x < 2^n → ∃ z : ℤ,
      run p (init B x) (slot (p.length-1)) = (z : ℚ) ∧
        z % 2 = Seeds.bit (T (decode n x))) :
    T ∈ classAt n p.length r := by
  rw [classAt,dif_pos hs]
  refine ⟨circ ha p,?_⟩
  have h := legal ha hc hs
  rw [outputs,dif_pos h]
  refine ⟨constant B p,formal_depth ha hc hs r hd,?_⟩
  intro a
  obtain ⟨x,rfl⟩ := (decode_bijective n).2 a
  obtain ⟨f,hf⟩ := circuit_exists (dag (circ ha p) hs h)
    (masked (coeff (circ ha p)) (mask (circ ha p)) (decode n x.val)) (constant B p)
  obtain ⟨z,hz,hbit⟩ := ho x.val x.isLt
  refine ⟨f,hf,z,?_,hbit⟩
  exact (circuit_run ha hc x.val hf ⟨p.length-1,by omega⟩).trans hz

end
end TensorLimits.Registers

namespace TensorLimits.Shapes
open scoped Classical
noncomputable section

/-- Every truth table admits the upper bound, at every depth. -/
theorem theorem_9_5_upper_shape (n r : ℕ) (hn : 2 ≤ n) (T : Input n → Bool) :
    ∃ s, T ∈ classAt n s r ∧ s * Seeds.tradeoff n r ≤ 121 * 2^n := by
  obtain ⟨B,p,ha,hc,hs,hsize,hd,ho⟩ :=
    Registers.upper_program n r hn (fun y => T (Registers.decode n y))
  exact ⟨p.length,Registers.transfer ha hc hs r T hd ho,hsize⟩

lemma positive_size {n s r : ℕ} {T : Input n → Bool} (hT : T ∈ classAt n s r) :
    0 < s := by
  by_contra h
  rw [classAt,dif_neg h] at hT
  exact hT

theorem theorem_9_5_lower_all (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Set (Input n → Bool), bad.ncard ≤ 2^(3*(2^n)/4) ∧
      ∀ T ∉ bad, ∀ s r, T ∈ classAt n s r → 2^n ≤ 3600*s*Seeds.tradeoff n r := by
  by_cases h : 5 ≤ n
  · exact theorem_9_5_lower n h
  refine ⟨∅,by simp,?_⟩
  intro T _ s r hT
  have hs : 1 ≤ s := positive_size hT
  have hr : 1 ≤ Seeds.tradeoff n r := le_min (Nat.one_le_pow _ _ (by decide)) (by omega)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 4)).trans
    (le_trans (by decide : 2^4 ≤ 3600*1*1) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hr))

/-- Theorem 9.5, with one exceptional set common to every depth.
Both directions concern the least number of arithmetic gates in classAt. -/
theorem theorem_9_5 (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Set (Input n → Bool), bad.ncard ≤ 2^(3*(2^n)/4) ∧
      ∀ T : Input n → Bool, ∀ r : ℕ, ∃ s : ℕ,
        IsLeast {m | T ∈ classAt n m r} s ∧
        s * Seeds.tradeoff n r ≤ 121 * 2^n ∧
        (T ∉ bad → 2^n ≤ 3600 * s * Seeds.tradeoff n r) := by
  obtain ⟨bad,hbad,hl⟩ := theorem_9_5_lower_all n hn
  refine ⟨bad,hbad,?_⟩
  intro T r
  obtain ⟨m,hm,hu⟩ := theorem_9_5_upper_shape n r hn T
  have hex : ∃ i, T ∈ classAt n i r := ⟨m,hm⟩
  refine ⟨Nat.find hex,⟨Nat.find_spec hex,fun _ hi => Nat.find_min' hex hi⟩,?_,
    fun ht => hl T ht _ r (Nat.find_spec hex)⟩
  exact (Nat.mul_le_mul_right _ (Nat.find_min' hex hm)).trans hu

end
end TensorLimits.Shapes
