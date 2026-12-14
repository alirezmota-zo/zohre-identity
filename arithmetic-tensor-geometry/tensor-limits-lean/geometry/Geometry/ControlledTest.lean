import Geometry.CatalogueData

/-! A finite, integer-tested search for exact rational decompositions.
The largest successful prefix grows without imposing an effective rate on
the fixed-base asymptotic rank theorem. -/
namespace TensorLimits.Controlled
open TensorLimits.Blocks TensorLimits.Persistence TensorLimits.Extremal
open Finset
variable {n j : ℕ}

abbrev Input := Σ d : ℕ, Cube d

def Good (p : Input) :=
  2 ≤ p.1 ∧ (∀ x y z, p.2 x y z = 0 ∨ p.2 x y z = 1) ∧ ∃ x y z, p.2 x y z = 1
instance (p : Input) : Decidable (Good p) := by unfold Good; infer_instance

def entry (p : Input) : Base := if h : Good p then ⟨p.1,h.1,p.2⟩ else unitBase

def listBase (i : ℕ) : Base :=
  match Encodable.decode (α:=Input) i with
  | none => unitBase
  | some p => entry p

theorem valid (i : ℕ) : Eligible (listBase i) := by
  unfold listBase
  split
  · exact unit_eligible
  · rename_i p _
    unfold entry
    split
    · rename_i h
      refine ⟨h.2.1,?_⟩
      intro e
      obtain ⟨x,y,z,he⟩ := h.2.2
      change p.2 = _ at e
      simp [e] at he
    · exact unit_eligible

theorem complete (B : Base) (h : Eligible B) : ∃ i, listBase i = B := by
  let p : Input := ⟨B.d,B.S⟩
  have hg : Good p := by
    refine ⟨B.two,h.1,?_⟩
    by_contra! hn
    exact h.2 (by funext i j k; exact (h.1 i j k).resolve_right (hn i j k))
  refine ⟨Encodable.encode p,?_⟩
  unfold listBase
  rw [Encodable.encodek]
  exact dif_pos hg

def u (j : ℕ) := 10161*j+8503
def v (j : ℕ) := 8503*j
def cap (n j : ℕ) := 2^(n/j)

theorem exponent_eq (hj : 0 < j) : (u j:ℝ)/v j = beta + 1/(j:ℝ) := by
  unfold u v beta
  push_cast
  field_simp

abbrev WitnessCode (B : Base) := Σ l : ℕ, Σ r : ℕ,
  Catalogue.Factor (B.d^l) r × Catalogue.Factor (B.d^l) r × Catalogue.Factor (B.d^l) r

def check (B : Base) (n j : ℕ) (p : WitnessCode B) :=
  0 < p.1 ∧ B.d^p.1 ≤ cap n j ∧ p.2.1^(v j) ≤ (B.d^p.1)^(u j) ∧
  ∀ x y z, B.power p.1 x y z =
    ∑ t : Fin p.2.1, p.2.2.1 t x * p.2.2.2.1 t y * p.2.2.2.2 t z

instance (B : Base) (n j : ℕ) (p : WitnessCode B) : Decidable (check B n j p) :=
  by unfold check; infer_instance

def headerFits (B : Base) (n k : ℕ) : Bool :=
  decide (B.d^(Nat.unpair k).1 ≤ n)

theorem fits_encoded (B : Base) (p : WitnessCode B) (hn : B.d^p.1 ≤ n) :
    headerFits B n (Encodable.encode p) = true := by
  rcases p with ⟨l,t⟩
  simp only [headerFits,Encodable.encode_sigma_val,Encodable.encode_nat,Nat.unpair_pair,
    decide_eq_true_eq]
  exact hn

/-- Reject oversized vector dimensions before decoding the arrays. -/
def inspect (B : Base) (n j k : ℕ) : Bool :=
  if headerFits B n k then
    match Encodable.decode (α:=WitnessCode B) k with
    | none => false
    | some p => decide (check B n j p)
  else false

def Accept (B : Base) (n j : ℕ) := ∃ k ≤ n, inspect B n j k = true
instance (B : Base) (n j : ℕ) : Decidable (Accept B n j) := by unfold Accept; infer_instance

theorem accept_of_check {B : Base} (p : WitnessCode B) (hs : Encodable.encode p ≤ n)
    (hfit : B.d^p.1 ≤ n) (hc : check B n j p) : Accept B n j := by
  refine ⟨Encodable.encode p,hs,?_⟩
  rw [inspect,if_pos (fits_encoded B p hfit),Encodable.encodek]
  exact decide_eq_true hc

theorem sound {B : Base} (h : Accept B n j) :
    ∃ l r, 0 < l ∧ B.d^l ≤ cap n j ∧ HasCP (B.power l) r ∧ r^(v j) ≤ (B.d^l)^(u j) := by
  obtain ⟨k,_,hk⟩ := h
  unfold inspect at hk
  by_cases hfit : headerFits B n k = true
  case neg => simp [hfit] at hk
  rw [if_pos hfit] at hk
  split at hk
  · contradiction
  · rename_i p _
    obtain ⟨hl,hd,hr,he⟩ := of_decide_eq_true hk
    refine ⟨p.1,p.2.1,hl,hd,?_,hr⟩
    have h := cp_sum univ p.2.2.1 p.2.2.2.1 p.2.2.2.2
    rw [card_univ,Fintype.card_fin] at h
    rw [show B.power p.1 = _ from funext fun x => funext fun y => funext fun z => he x y z]
    exact h

theorem comparison (upper : UniversalUpper) (B : Base) (hb : Eligible B) (hj : 0 < j) :
    ∃ l r, 0 < l ∧ Lifts.Can (asInt B) 0 l r ∧ r^(v j) ≤ (B.d^l)^(u j) := by
  have hp : 0 < (B.d:ℝ) := zero_lt_one.trans (d_gt_one B)
  have hv : 0 < v j := by unfold v; positivity
  have ha : Lifts.rate (asInt B) 0 < (B.d:ℝ)^((u j:ℝ)/v j) := by
    rw [exponent_eq hj]
    exact (upper B hb).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (d_gt_one B)
      (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨l,r,hl,hc,hr⟩ := (Lifts.rate_lt_iff (by positivity)).mp ha
  refine ⟨l,r,hl,hc,?_⟩
  have hh := pow_le_pow_left₀ (by positivity) hr.le (v j)
  rw [← pow_mul, Nat.mul_comm l (v j),pow_mul,← Real.rpow_mul_natCast hp.le,
    div_mul_cancel₀ _ (by positivity),Real.rpow_natCast,← pow_mul,Nat.mul_comm (u j) l,pow_mul] at hh
  exact_mod_cast hh

theorem eventual (upper : UniversalUpper) (B : Base) (hb : Eligible B) (hj : 0 < j) :
    ∃ n₀, ∀ n ≥ n₀, Accept B n j := by
  obtain ⟨l,r,hl,⟨A,hA,ι,fi,hι,x,y,z,hcp⟩,hr⟩ := comparison upper B hb hj
  let e := (Fintype.equivFinOfCardEq hι).symm
  let f := digits B l
  let p : WitnessCode B := ⟨l,r,(fun i k => x (e i) (f k)),
    (fun i k => y (e i) (f k)),(fun i k => z (e i) (f k))⟩
  refine ⟨Encodable.encode p+B.d^l*j,?_⟩
  intro n hn
  apply accept_of_check p (by omega) ((Nat.le_mul_of_pos_right _ hj).trans
    (show B.d^l*j ≤ n by omega))
  refine ⟨hl,?_,hr,?_⟩
  · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_div_iff_mul_le hj).mpr (show B.d^l*j ≤ n by omega)))
  · intro a b c
    have h := hA (f a) (f b) (f c)
    rw [zero_dvd_iff,sub_eq_zero] at h
    change B.power l a b c = _
    rw [← digits_power hb]
    change (Lifts.power (asInt B) l (f a) (f b) (f c) : ℚ) = _
    rw [h,hcp]
    exact (Fintype.sum_equiv e
      (fun t => x (e t) (f a)*y (e t) (f b)*z (e t) (f c))
      (fun t => x t (f a)*y t (f b)*z t (f c)) (fun _ => rfl)).symm

def Ready (n j : ℕ) := ∀ i < j, Accept (listBase i) n j
instance (n j : ℕ) : Decidable (Ready n j) := by unfold Ready; infer_instance
def stage (n : ℕ) := Nat.findGreatest (Ready n) n

theorem ready (n : ℕ) : Ready n (stage n) :=
  Nat.findGreatest_spec (Nat.zero_le n) (show Ready n 0 by simp [Ready])

theorem stage_le (n : ℕ) : stage n ≤ n := Nat.findGreatest_le n

theorem stage_large (upper : UniversalUpper) (hj : 0 < j) :
    ∃ n₀, ∀ n ≥ n₀, j ≤ stage n := by
  have aux (k : ℕ) : ∃ m, ∀ n ≥ m, ∀ i < k, Accept (listBase i) n j := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨t,ht⟩ := eventual upper _ (valid k) hj
      refine ⟨m+t,?_⟩
      intro n hn i hi
      by_cases h : i = k
      · subst i; exact ht _ (by omega)
      · exact hm n (by omega) i (by omega)
  obtain ⟨m,hm⟩ := aux j
  exact ⟨m+j,fun n hn => Nat.le_findGreatest (by omega) (show Ready n j from hm n (by omega))⟩

end TensorLimits.Controlled
