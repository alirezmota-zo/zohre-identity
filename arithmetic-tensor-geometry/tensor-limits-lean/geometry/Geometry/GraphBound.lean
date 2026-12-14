import Geometry.WeightedEval
import Geometry.ActiveRecords
import Geometry.Profiles
import TensorLimits.Expansion

/-! Theorem 9.1. The count is over actual rational assignments.
Each edge coefficient is stored as its integral valuation and rational
unit. The cover is first by charges and residues, then by tight faces. -/
namespace TensorLimits.GraphCount
noncomputable section
open TensorLimits.Signatures TensorLimits.Records
open TensorLimits.Depth TensorLimits.Products TensorLimits.Charge
open Finset
open scoped Classical

variable {X A E I : Type} [Fintype A] [Fintype I] [Fintype E]
  {d S : ℕ} {g : Graph (Fin d) E I}

theorem split_count {H B : Type} [Fintype B] (F : X → B) (T : X → H)
    (s : Finset H) (h : ∀ x, T x ∈ s) (C : ℕ)
    (hf : ∀ (Y : Type) [Nonempty Y] (f : Y → X), (∀ x y, T (f x) = T (f y)) →
      (Set.range (fun y => F (f y))).ncard ≤ C) :
    (Set.range F).ncard ≤ s.card*C := by
  let R := fun i => Set.range (fun x : {x // T x = i} => F x.val)
  have hb (i : H) (_ : i ∈ s) : (R i).ncard ≤ C := by
    cases isEmpty_or_nonempty {x // T x = i} with
    | inl he =>
      have hr : R i = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro _ ⟨x,_⟩
        exact he.false x
      simp [hr]
    | inr hn => exact hf _ Subtype.val (fun x y => x.property.trans y.property.symm)
  apply le_trans _ (union_bound C s R hb)
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨x,rfl⟩
  exact ⟨_,h x,⟨x,rfl⟩,rfl⟩

theorem records_count (hg : Function.Injective g.leaf) (P : X → Profile g)
    (hs : ∀ x, ∑ v, bits ((P x).t v) ≤ S)
    (Ts : List (Tree E I)) (ht : ∀ s ∈ Ts, Good g g.root s)
    (u : A → Tree E I → ℚ) (hu : ∀ a s, Local (u a s))
    (z : X → I → ℚ) (hz : ∀ x i, Local (z x i)) (F : X → A → Bool)
    (hf : ∀ x a, Parity (Records.eval (P x) Ts (u a) (z x)) (if F x a then 1 else 0)) :
    (Set.range F).ncard ≤ 2^(6*d+8*Fintype.card I+5*S) := by
  obtain ⟨s,hs',hc⟩ := codes d S
  let C := 2^(8*Fintype.card I+2*S)
  calc
    _ ≤ s.card * (2^(5*d) * C) := by
      apply split_count F (fun x => marker (P x)) s
        (fun x => hc _ _ (P x).tlo (hs x))
      intro Y hy f h
      let y := Classical.choice hy
      let Q := P (f y)
      obtain ⟨t,ht',htq,he⟩ := face_tags Q
      apply le_trans _ (Nat.mul_le_mul_right C ht')
      apply split_count _ (fun i => face Q (P (f i))) t (fun i => htq _ (h y i))
      intro Z zw j heq
      let w := Classical.choice zw
      exact one_record hg (P (f (j w))) (hs _) Ts ht u hu (fun i => P (f (j i)))
        (fun i => he _ _ (h y _) (h y _) (heq w i))
        (fun i => z (f (j i))) (fun i => hz _) (fun i => F (f (j i))) (fun i => hf _)
    _ ≤ 2^(3*S+d) * (2^(5*d)*C) := Nat.mul_le_mul_right _ hs'
    _ = _ := by unfold C; rw [← pow_add,← pow_add]; congr 1; omega

/-- A valuation budget can be certified by any through-vertex lower
bounds. The minimum attained charge is described by Records.charge_spec. -/
def Within (g : Graph (Fin d) E I) (k : E → ℚ) (x : I → ℚ) (S : ℕ) : Prop :=
  ∃ t : Fin d → ℤ, (∀ v, -1 ≤ t v) ∧ (∑ v, bits (t v)) ≤ S ∧
    ∀ s, Good g g.root s → ∀ a ∈ s, ∀ n, Valuation (product (atomValue g k x) s) n →
      -t (node g a) ≤ n

theorem bits_mono {t u : ℤ} (h : t ≤ u) : bits t ≤ bits u := by
  unfold bits
  split
  · exact Nat.zero_le _
  · rw [if_neg (show ¬u < 0 by omega)]
    exact Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr
      ((Nat.log2_self_le (by omega)).trans (by omega)))

omit [Fintype I] [Fintype E] in
theorem within_iff (P : Profile g) (k : E → ℚ) (hk : ∀ e, Valuation (k e) 0)
    (x z : I → ℚ) (hr : Represents P x z) (hz : ∀ i, Local (z i)) :
    Within g k x S ↔ ∑ v, bits (P.t v) ≤ S := by
  have ht := charge_spec P k hk x z hr hz
  constructor
  · rintro ⟨t,hl,hs,h⟩
    refine le_trans (sum_le_sum ?_) hs
    intro v _
    apply bits_mono
    by_cases h0 : 0 ≤ P.t v
    · obtain ⟨s,hg,⟨a,ha,rfl⟩,hn⟩ := (ht v).2.2 h0
      have := h s hg a ha _ hn
      omega
    · have := hl v
      omega
  · intro hs
    exact ⟨P.t,P.tlo,hs,fun s hg a ha => (ht _).2.1 s hg ⟨a,ha,rfl⟩⟩

def masked (k : E → ℚ) (mask : A → E → Bool) (a : A) (e : E) : ℚ :=
  if mask a e then k e else 0

def readings (G : DAG g) (k : E → ℚ) (mask : A → E → Bool) (S : ℕ) : Set (A → Bool) :=
  {F | ∃ x : I → ℚ, Within g k x S ∧ ∀ a, ∃ f : Fin d → ℚ,
    Circuit G (masked k mask a) x f ∧ Parity (f g.root) (if F a then 1 else 0)}

theorem theorem_9_1 (G : DAG g) (k : E → ℚ) (hk : ∀ e, Valuation (k e) 0)
    (mask : A → E → Bool) (S : ℕ) :
    (readings G k mask S).ncard ≤ 2^(6*d+8*Fintype.card I+5*S) := by
  let R := readings G k mask S
  let F : R → A → Bool := Subtype.val
  have he : Set.range F = R := by ext y; exact ⟨by rintro ⟨x,rfl⟩; exact x.property,
    fun h => ⟨⟨y,h⟩,rfl⟩⟩
  have hF : ∀ y : R, ∃ x : I → ℚ, Within g k x S ∧ ∀ a, ∃ f : Fin d → ℚ,
      Circuit G (masked k mask a) x f ∧ Parity (f g.root) (if F y a then 1 else 0) :=
    fun y => y.property
  choose x hs hf using hF
  choose P z hz hr using fun y => represents_exists G (x y)
  have hp y := (within_iff (P y) k hk (x y) (z y) (hr y) (hz y)).mp (hs y)
  have hg : Function.Injective g.leaf := by
    intro i j hij
    exact Sum.inr.inj (G.exclusive (.inr i) j hij)
  change R.ncard ≤ _
  rw [← he]
  apply records_count hg P hp (expansions G) (expansions_good G)
    (fun a => product (atomUnit (masked k mask a)))
    (fun a => unit_local _ (mask_local k hk (mask a))) z hz F
  intro y a
  obtain ⟨f,hc,ha⟩ := hf y a
  rw [eval_eq _ _ _ _ (hr y),expansions,expansion_value G _ _ f hc _ _ (by omega)]
  exact ha
end
end TensorLimits.GraphCount
