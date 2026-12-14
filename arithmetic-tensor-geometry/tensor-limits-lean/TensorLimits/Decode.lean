import Std

/-!
The descending group procedure in Theorems 12.1 and 12.4.
The coefficient matrices are indexed by arbitrary row and column types.
All calculations are integral, including the final error bound after
clearing the common denominator.  Column-dependent positions allow
different squaring heights in the same construction.
-/

namespace TensorLimits.Decode

variable {α β : Type}

def total (f : α → Int) : List α → Int
  | [] => 0
  | a :: as => f a + total f as

/-- Each stripped row V i j has power of two A (group i) j removed. -/
structure System (α β : Type) where
  cols : List β
  group : α → Nat
  A : Nat → β → Nat
  V : α → β → Int
  B : Nat
  b : Nat
  P : Nat
  h : Nat
  inside : ∀ i, group i < B
  room : P ≤ b
  fits : ∀ t, t < B → ∀ j, A t j + P ≤ b
  gap : ∀ t, t+1 < B → ∀ j, A t j + P ≤ A (t+1) j

namespace System

variable (S : System α β)

def linear (u : β → Int) (i : α) := total (fun j => S.V i j * u j) S.cols

/-- Modular form of surjectivity at depth h, imposed separately on each
group. Only this linear algebra hypothesis is used by the decoder. -/
def Covers : Prop :=
  ∀ t, t < S.B → ∀ z : α → Int, ∃ u : β → Int, ∀ i, S.group i = t →
    ∃ k : Int, S.linear u i = 2^S.h * z i + 2^S.P * k

def coeff (c : β → Int) (i : α) :=
  total (fun j => (2:Int)^S.A (S.group i) j * S.V i j * c j) S.cols

def adjust (t : Nat) (c u : β → Int) (j : β) :=
  c j + 2^(S.b-S.P-S.A t j) * u j

theorem separated {t v : Nat} (ht : t < v) (hv : v < S.B) (j : β) :
    S.A t j + S.P ≤ S.A v j := by
  induction v with
  | zero => omega
  | succ v ih =>
    have hs := S.gap v hv j
    by_cases h : t = v
    · rwa [h]
    have := ih (by omega) (by omega)
    omega

theorem jump (i : α) (t e : Nat) (d : β → Nat) (c u : β → Int)
    (he : ∀ j, S.A (S.group i) j + (S.b - S.P - S.A t j) = e + d j) :
    S.coeff (S.adjust t c u) i =
      S.coeff c i + 2^e * total (fun j => (2:Int)^d j * S.V i j * u j) S.cols := by
  unfold coeff
  induction S.cols with
  | nil => simp [total]
  | cons j js ih =>
    have hpow : (2:Int)^S.A (S.group i) j * 2^(S.b - S.P - S.A t j) = 2^e * 2^d j := by
      rw [← Int.pow_add,he,Int.pow_add]
    rw [total,total,total,ih,adjust]
    grind

theorem jump_here (i : α) (t : Nat) (c u : β → Int) (hi : S.group i = t) :
    S.coeff (S.adjust t c u) i = S.coeff c i + 2^(S.b-S.P) * S.linear u i := by
  have hj := S.jump i t (S.b-S.P) (fun _ => 0) c u (by
    intro j
    have := S.fits (S.group i) (S.inside i) j
    rw [← hi]
    dsimp only
    omega)
  simpa [linear] using hj

theorem jump_past (i : α) (t : Nat) (c u : β → Int) (hi : t < S.group i) :
    ∃ k : Int, S.coeff (S.adjust t c u) i = S.coeff c i + 2^S.b * k := by
  refine ⟨_,S.jump i t S.b (fun j => S.A (S.group i) j - S.A t j - S.P) c u ?_⟩
  intro j
  have := S.separated hi (S.inside i) j
  have := S.fits t (Nat.lt_trans hi (S.inside i)) j
  dsimp only
  omega

def unit (w : Int) := w * 2^(S.b-S.P+S.h)

/-- A one-sided error in units of 2⁻ᵇ, with an arbitrary modular shift. -/
def Correct (w : Int) (y : α → Int) (c : β → Int) (i : α) : Prop :=
  ∃ k r : Int, 0 ≤ r ∧ r < S.unit w ∧
    2^S.b * y i = w * S.coeff c i + w * 2^S.b * k + r

theorem preserve (w : Int) (y : α → Int) (c u : β → Int) (i : α) (t : Nat)
    (hi : t < S.group i) (hc : S.Correct w y c i) :
    S.Correct w y (S.adjust t c u) i := by
  obtain ⟨k,r,hr,hr',he⟩ := hc
  obtain ⟨m,hm⟩ := S.jump_past i t c u hi
  exact ⟨k-m,r,hr,hr',by rw [hm,he]; grind⟩

theorem current (cover : S.Covers) (w : Int) (hw : 0 < w) (y : α → Int)
    (c : β → Int) (t : Nat) (ht : t < S.B) :
    ∃ u : β → Int, ∀ i, S.group i = t → S.Correct w y (S.adjust t c u) i := by
  let R (i : α) := (2:Int)^S.b * y i - w * S.coeff c i
  have hp : 0 < S.unit w := Int.mul_pos hw (Int.pow_pos (by decide))
  obtain ⟨u,hu⟩ := cover t ht (fun i => R i / S.unit w)
  refine ⟨u,?_⟩
  intro i hi
  obtain ⟨k,hk⟩ := hu i hi
  refine ⟨-k,R i % S.unit w,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp,?_⟩
  rw [S.jump_here i t c u hi,hk]
  have hd := Int.emod_add_mul_ediv (R i) (S.unit w)
  have he : (2:Int)^(S.b-S.P) * 2^S.P = 2^S.b := by
    rw [← Int.pow_add,Nat.sub_add_cancel S.room]
  have hx : S.unit w = w * (2^(S.b-S.P) * 2^S.h) := by rw [unit,Int.pow_add]
  have hy : R i = 2^S.b * y i - w * S.coeff c i := rfl
  grind

theorem descending (cover : S.Covers) (w : Int) (hw : 0 < w) (y : α → Int)
    (n : Nat) (hn : n ≤ S.B) :
    ∃ c : β → Int, ∀ i, S.B ≤ S.group i + n → S.Correct w y c i := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    intro i hi
    have := S.inside i
    omega
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih (by omega)
    let t := S.B - (n+1)
    obtain ⟨u,hu⟩ := S.current cover w hw y c t (by unfold t; omega)
    refine ⟨S.adjust t c u,?_⟩
    intro i hi
    by_cases he : S.group i = t
    · exact hu i he
    · exact S.preserve w y c u i t (by unfold t at *; omega) (hc i (by unfold t at *; omega))

theorem all_coefficients (cover : S.Covers) (w : Int) (hw : 0 < w) (y : α → Int) :
    ∃ c : β → Int, ∀ i, S.Correct w y c i := by
  obtain ⟨c,hc⟩ := S.descending cover w hw y S.B (Nat.le_refl _)
  exact ⟨c,fun i => hc i (by omega)⟩

end System

theorem total_append (f : α → Int) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Int.add_assoc]

theorem total_map (f : β → Int) (g : α → β) (xs : List α) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

/-- Bit masks are used for both inputs and squarefree monomials. -/
inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons {n : Nat} : Bool → Bits n → Bits (n+1)

namespace Bits

variable {n : Nat}

/-- Monomials nonzero on x, obtained by choosing a subset of its ones. -/
def active : {n : Nat} → Bits n → List (Bits n)
  | _, .nil => [.nil]
  | _, .cons false x => x.active.map (.cons false)
  | _, .cons true x => x.active.map (.cons false) ++ x.active.map (.cons true)

theorem length_active (x : Bits n) : x.active.length ≤ 2^n := by
  induction x with
  | nil => decide
  | cons b x ih =>
    cases b <;> simp only [active,List.length_append,List.length_map,Nat.pow_succ] <;> omega

def eval (c : Bits n → Int) (x : Bits n) := total c x.active

/-- Finite differences give the multilinear coefficients over the integers. -/
def transform : {n : Nat} → (Bits n → Int) → Bits n → Int
  | _, f, .nil => f .nil
  | _, f, .cons false x => transform (fun y => f (.cons false y)) x
  | _, f, .cons true x => transform (fun y => f (.cons true y) - f (.cons false y)) x

theorem inversion (f : Bits n → Int) (x : Bits n) : eval (transform f) x = f x := by
  unfold eval
  induction x with
  | nil => simp [total,transform,active]
  | cons b x ih =>
    cases b with
    | false =>
      rw [active,total_map]
      exact ih (fun y => f (.cons false y))
    | true =>
      rw [active,total_append,total_map,total_map]
      simp only [transform,ih]
      omega
end Bits

namespace System

variable (S : System α β)

theorem sum_error {w : Int} {y : α → Int} {c : β → Int} (hc : ∀ i, S.Correct w y c i)
    (xs : List α) :
    ∃ k r : Int, 0 ≤ r ∧ r ≤ (xs.length : Int) * S.unit w ∧
      2^S.b * total y xs = w * total (S.coeff c) xs + w * 2^S.b * k + r := by
  induction xs with
  | nil => exact ⟨0,0,by decide,by simp,by simp [total]⟩
  | cons x xs ih =>
    obtain ⟨k,r,hr,hu,he⟩ := ih
    obtain ⟨a,b,hb,hv,hf⟩ := hc x
    refine ⟨a+k,b+r,by omega,?_,?_⟩
    · simp only [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
    · rw [total,total,Int.mul_add,hf,he]
      grind

theorem precision {w K : Int} {n : Nat} (hw : 0 < w) (hk : 0 < K)
    (hs : w * K * 2^(S.h+n) ≤ 2^S.P)
    (m : Nat) (hm : m ≤ 2^n) :
    (m : Int) * S.unit w * K ≤ 2^S.b := by
  have hm' : (m : Int) ≤ (2:Int)^n := by
    have he : ((2^n : Nat) : Int) = (2:Int)^n := by rw [Int.natCast_pow]; rfl
    rw [← he]; omega
  have hpos : 0 ≤ S.unit w := Int.le_of_lt (Int.mul_pos hw (Int.pow_pos (by decide)))
  have h₁ := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right hm' hpos) (Int.le_of_lt hk)
  have h₂ := Int.mul_le_mul_of_nonneg_left hs
    (Int.le_of_lt (Int.pow_pos (by decide : (0:Int) < 2) (m := S.b-S.P)))
  rw [← Int.pow_add,Nat.sub_add_cancel S.room,Int.pow_add] at h₂
  refine Int.le_trans h₁ ?_
  rw [unit,Int.pow_add]
  grind

def readout {n : Nat} (A : System (Bits n) β) (w : Int) (c : β → Int) (x : Bits n) : Rat :=
  ((w * Bits.eval (A.coeff c) x : Int) : Rat) / ((2^A.b : Int) : Rat)

/-- Exact numerator, common output denominator and coefficient-to-table
error conversion.  This holds for every integer target, including binary. -/
theorem full_reading_int {n : Nat} (A : System (Bits n) β) (cover : A.Covers)
    {w K : Int} (hw : 0 < w) (hk : 0 < K)
    (hs : w * K * 2^(A.h+n) ≤ 2^A.P) (T : Bits n → Int) :
    ∃ c : β → Int, ∀ x, ∃ k r : Int, 0 ≤ r ∧ r*K ≤ 2^A.b ∧
      2^A.b * T x = w * Bits.eval (A.coeff c) x + w * 2^A.b * k + r := by
  obtain ⟨c,hc⟩ := A.all_coefficients cover w hw (Bits.transform T)
  refine ⟨c,?_⟩
  intro x
  obtain ⟨k,r,hr,hu,he⟩ := A.sum_error hc x.active
  refine ⟨k,r,hr,Int.le_trans (Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hk))
    (A.precision hw hk hs _ x.length_active),?_⟩
  rw [← Bits.inversion T x]
  exact he

theorem from_cleared {B T w F k r K : Int} (hb : 0 < B) (hk : 0 < K)
    (hr : 0 ≤ r) (hu : r*K ≤ B) (he : B*T = w*F + w*B*k + r) :
    let Z := ((w*F : Int) : Rat) / (B : Rat)
    Z * B = ((w*F : Int) : Rat) ∧
      0 ≤ (T : Rat) - Z - (w : Rat)*k ∧ (T : Rat) - Z - (w : Rat)*k ≤ 1/(K : Rat) := by
  intro Z
  have hb' := Rat.intCast_pos.mpr hb
  have hk' := Rat.intCast_pos.mpr hk
  have hz : Z * B = ((w*F : Int) : Rat) := Rat.div_mul_cancel (by
    rw [Ne,Rat.intCast_eq_zero_iff]; omega)
  have hx : ((T : Rat) - Z - (w : Rat)*k) * B = r := by
    have hh := congrArg (fun a : Int => (a : Rat)) he
    simp only [Rat.intCast_mul,Rat.intCast_add] at hh hz
    grind
  refine ⟨hz,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ hb'
    rw [hx,Rat.zero_mul]
    exact Rat.intCast_nonneg.mpr hr
  · apply Rat.le_of_mul_le_mul_right _ hk'
    rw [Rat.div_mul_cancel (by rw [Ne,Rat.intCast_eq_zero_iff]; omega)]
    apply Rat.le_of_mul_le_mul_right _ hb'
    rw [Rat.mul_assoc,Rat.mul_comm (K:Rat),← Rat.mul_assoc,hx,Rat.one_mul,← Rat.intCast_mul]
    exact Rat.intCast_le_intCast.mpr hu

/-- Complete reading on the entire cube.  The first conjunct is the
global output grid certificate. The same integer parameters are used at
every input. For binary targets take T with values in {0,1}. -/
theorem full_reading {n : Nat} (A : System (Bits n) β) (cover : A.Covers)
    {w K : Int} (hw : 0 < w) (hk : 0 < K)
    (hs : w * K * 2^(A.h+n) ≤ 2^A.P) (T : Bits n → Int) :
    ∃ c : β → Int, ∀ x,
      A.readout w c x * (2:Rat)^A.b = ((w * Bits.eval (A.coeff c) x : Int) : Rat) ∧
      ∃ k : Int, 0 ≤ (T x : Rat) - A.readout w c x - (w : Rat)*k ∧
        (T x : Rat) - A.readout w c x - (w : Rat)*k ≤ 1/(K : Rat) := by
  obtain ⟨c,hc⟩ := A.full_reading_int cover hw hk hs T
  refine ⟨c,?_⟩
  intro x
  obtain ⟨k,r,hr,hu,he⟩ := hc x
  have hx := from_cleared (Int.pow_pos (by decide : (0:Int) < 2)) hk hr hu he
  refine ⟨?_,k,hx.2⟩
  have hp : ((2^A.b : Int) : Rat) = (2:Rat)^A.b := by rw [Rat.intCast_pow]; rfl
  rw [← hp]
  exact hx.1


/-! Lifting from the leading blocks. Only the congruence modulo 2^(h+1)
is needed, even if the group adjustment uses a much larger modulus. -/

/-- Surjectivity at depth h over the rationals integral at two, expressed
on integral targets after clearing a common odd denominator 1+2d. -/
def Leading (V₀ : α → β → Int) : Prop :=
  ∀ t, t < S.B → ∀ z : α → Int, ∃ u : β → Int, ∃ d : Int, ∀ i, S.group i = t →
    total (fun j => V₀ i j * u j) S.cols = (1+2*d) * 2^S.h * z i

def Congruent (V₀ : α → β → Int) : Prop :=
  ∀ i j, ∃ k : Int, S.V i j = V₀ i j + 2^(S.h+1) * k

theorem congruent_linear (V₀ : α → β → Int) (hc : S.Congruent V₀) (u : β → Int) (i : α) :
    ∃ k : Int, S.linear u i = total (fun j => V₀ i j * u j) S.cols + 2^(S.h+1) * k := by
  unfold linear
  induction S.cols with
  | nil => exact ⟨0,by simp [total]⟩
  | cons j js ih =>
    obtain ⟨a,ha⟩ := hc i j
    obtain ⟨b,hb⟩ := ih
    refine ⟨a*u j+b,?_⟩
    rw [total,total,ha,hb]
    grind

theorem lifted_add (u v : β → Int) (i : α) :
    S.linear (fun j => u j + 2*v j) i = S.linear u i + 2*S.linear v i := by
  unfold linear
  induction S.cols with
  | nil => simp [total]
  | cons j js ih =>
    rw [total,total,total,ih]
    grind

theorem lift_precision (V₀ : α → β → Int) (hs : S.Leading V₀) (hc : S.Congruent V₀)
    (t : Nat) (ht : t < S.B) (z : α → Int) (e : Nat) :
    ∃ u : β → Int, ∀ i, S.group i = t →
      ∃ k : Int, S.linear u i = 2^S.h * z i + 2^(S.h+e) * k := by
  induction e generalizing z with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    intro i _
    refine ⟨-z i,?_⟩
    have hz : S.linear (fun _ => 0) i = 0 := by
      unfold linear
      induction S.cols with
      | nil => rfl
      | cons j js ih => rw [total,ih]; simp
    rw [hz,Nat.add_zero]
    grind
  | succ e ih =>
    obtain ⟨u,d,hu⟩ := hs t ht z
    let m := (2:Int)^(S.h+1)
    let R (i : α) := (2^S.h * z i - S.linear u i) / m
    have hR (i : α) (hi : S.group i = t) : S.linear u i + m*R i = 2^S.h * z i := by
      obtain ⟨k,hk⟩ := S.congruent_linear V₀ hc u i
      rw [hu i hi] at hk
      have hm : m ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
      have he : 2^S.h * z i - S.linear u i = m * (-(d*z i+k)) := by
        rw [hk,Int.pow_succ]
        unfold m
        rw [Int.pow_succ]
        grind
      dsimp only [R]
      rw [he,Int.mul_ediv_cancel_left _ hm]
      omega
    obtain ⟨v,hv⟩ := ih R
    refine ⟨fun j => u j + 2*v j,?_⟩
    intro i hi
    obtain ⟨k,hk⟩ := hv i hi
    have hh := hR i hi
    unfold m at hh
    rw [Int.pow_succ] at hh
    refine ⟨k,?_⟩
    rw [S.lifted_add,hk,← Nat.add_assoc,Int.pow_succ]
    grind

theorem leading_covers (V₀ : α → β → Int) (hs : S.Leading V₀) (hc : S.Congruent V₀) :
    S.Covers := by
  intro t ht z
  obtain ⟨u,hu⟩ := S.lift_precision V₀ hs hc t ht z S.P
  refine ⟨u,?_⟩
  intro i hi
  obtain ⟨k,hk⟩ := hu i hi
  refine ⟨2^S.h*k,?_⟩
  rw [hk,Int.pow_add]
  grind

/-- Combining local surjectivity, the leading block calculation, all
group updates, Boolean evaluation and the rational error certificate. -/
theorem reading_from_leading {n : Nat} (A : System (Bits n) β)
    (V₀ : Bits n → β → Int) (hl : A.Leading V₀) (hc : A.Congruent V₀)
    {w K : Int} (hw : 0 < w) (hk : 0 < K)
    (hs : w * K * 2^(A.h+n) ≤ 2^A.P) (T : Bits n → Int) :
    ∃ c : β → Int, ∀ x,
      A.readout w c x * (2:Rat)^A.b = ((w * Bits.eval (A.coeff c) x : Int) : Rat) ∧
      ∃ k : Int, 0 ≤ (T x : Rat) - A.readout w c x - (w : Rat)*k ∧
        (T x : Rat) - A.readout w c x - (w : Rat)*k ≤ 1/(K : Rat) :=
  A.full_reading (A.leading_covers V₀ hl hc) hw hk hs T

end System
end TensorLimits.Decode
