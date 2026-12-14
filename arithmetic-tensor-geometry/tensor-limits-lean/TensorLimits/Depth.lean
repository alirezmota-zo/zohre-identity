import Std

/-!
Local arithmetic of the cancellation records in Sections 9 and 10.

A formal term is a list of occurrences, so repeated use of a gate is
counted with multiplicity. A coefficient, too, may be treated as a leaf.
A mask takes values zero or one after the expansion has been formed.
The estimates below permit arbitrary masks integral at two.
-/

namespace TensorLimits.Depth

/-- Odd-denominator rational, without a choice of normal form. -/
def Local (q : Rat) : Prop :=
  ∃ a d : Int, d % 2 = 1 ∧ q * (d : Rat) = (a : Rat)

namespace Local

theorem int (x : Int) : Local (x : Rat) :=
  ⟨x, 1, by decide, by simp⟩

theorem zero : Local 0 := by simpa using int 0
theorem one : Local 1 := by simpa using int 1
theorem two : Local 2 := by exact int 2

theorem add {x y : Rat} (hx : Local x) (hy : Local y) : Local (x + y) := by
  obtain ⟨a, d, hd, hx⟩ := hx
  obtain ⟨b, e, he, hy⟩ := hy
  refine ⟨a * e + b * d, d * e, ?_, ?_⟩
  · rw [Int.mul_emod, hd, he]; decide
  · simp only [Rat.intCast_mul, Rat.intCast_add]
    grind

theorem mul {x y : Rat} (hx : Local x) (hy : Local y) : Local (x * y) := by
  obtain ⟨a, d, hd, hx⟩ := hx
  obtain ⟨b, e, he, hy⟩ := hy
  refine ⟨a * b, d * e, ?_, ?_⟩
  · rw [Int.mul_emod, hd, he]; decide
  · simp only [Rat.intCast_mul]
    grind

theorem pow {x : Rat} (hx : Local x) (n : Nat) : Local (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [Rat.pow_succ]; exact ih.mul hx

theorem zpow {x : Rat} (hx : Local x) (n : Int) (hn : 0 ≤ n) : Local (x ^ n) := by
  simpa only [← Rat.zpow_natCast, Int.toNat_of_nonneg hn] using hx.pow n.toNat

end Local

/-- Equality modulo twice the local ring makes sense even for nonintegral summands. -/
def Agree (x y : Rat) : Prop := ∃ e, Local e ∧ x = y + 2 * e

namespace Agree

theorem refl (x : Rat) : Agree x x :=
  ⟨0, Local.zero, by grind⟩

theorem add {x y z w : Rat} (h : Agree x y) (h' : Agree z w) :
    Agree (x + z) (y + w) := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := h'
  exact ⟨e+f, he.add hf, by grind⟩

theorem scale {x y t : Rat} (h : Agree x y) (ht : Local t) :
    Agree (t*x) (t*y) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨t*e, ht.mul he, by grind⟩

theorem local_of {x y : Rat} (h : Agree x y) (hy : Local y) : Local x := by
  obtain ⟨e, he, rfl⟩ := h
  exact hy.add (Local.two.mul he)

theorem parity {a b : Int} (h : Agree (a : Rat) (b : Rat)) : a % 2 = b % 2 := by
  obtain ⟨e, ⟨u,d,hd,he⟩,hab⟩ := h
  have hc : (a-b)*d = 2*u := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_ofNat]
    grind
  have hh := congrArg (fun x : Int => x % 2) hc
  change (a-b)*d%2 = 2*u%2 at hh
  rw [Int.mul_emod, hd, Int.mul_one, Int.emod_emod, Int.mul_emod 2] at hh
  omega

end Agree

variable {ι : Type}

inductive Poly (ι : Type) where
  | c (t : Rat)
  | v (i : ι)
  | add (x y : Poly ι)
  | mul (x y : Poly ι)

def Poly.eval (z : ι → Rat) : Poly ι → Rat
  | .c t => t
  | .v i => z i
  | .add x y => x.eval z + y.eval z
  | .mul x y => x.eval z * y.eval z

/-- Natural weights can encode any finite rational weights by clearing denominators. -/
def Poly.wdeg (w : ι → Nat) : Poly ι → Nat
  | .c _ => 0
  | .v i => w i
  | .add x y => max (x.wdeg w) (y.wdeg w)
  | .mul x y => x.wdeg w + y.wdeg w

def units (z : ι → Rat) : List ι → Rat
  | [] => 1
  | i :: is => (1 + 2*z i) * units z is

def trunc : List ι → Nat → Poly ι
  | [], _ => .c 1
  | _::_, 0 => .c 1
  | i::is, a+1 => .add (trunc is (a+1)) (.mul (.mul (.c 2) (.v i)) (trunc is a))

theorem trunc_degree (w : ι → Nat) (is : List ι) (a B : Nat)
    (h : ∀ i ∈ is, w i ≤ B) : (trunc is a).wdeg w ≤ a * B := by
  induction is generalizing a with
  | nil => simp [trunc, Poly.wdeg]
  | cons i is ih =>
    have h' : ∀ j ∈ is, w j ≤ B := fun j hj => h j (by simp [hj])
    have hi := h i (by simp)
    cases a with
    | zero => simp [trunc, Poly.wdeg]
    | succ a =>
      have h₁ := ih a h'
      have h₂ := ih (a+1) h'
      simp only [trunc, Poly.wdeg]
      rw [Nat.succ_mul] at h₂ ⊢
      omega

theorem units_local (z : ι → Rat) (hz : ∀ i, Local (z i)) (is : List ι) :
    Local (units z is) := by
  induction is with
  | nil => exact Local.one
  | cons i is ih => exact (Local.one.add (Local.two.mul (hz i))).mul ih

theorem trunc_error (z : ι → Rat) (hz : ∀ i, Local (z i)) (is : List ι) (a : Nat) :
    ∃ t, Local t ∧ (trunc is a).eval z = units z is + 2^(a+1) * t := by
  induction is generalizing a with
  | nil => exact ⟨0, Local.zero, by simp only [trunc, Poly.eval, units]; grind⟩
  | cons i is ih =>
    cases a with
    | zero =>
      obtain ⟨t, ht, ht'⟩ := ih 0
      refine ⟨t + (-1)*(z i * units z is), ht.add ((Local.int (-1)).mul
        ((hz i).mul (units_local z hz is))), ?_⟩
      have hc : (trunc is 0).eval z = 1 := by cases is <;> rfl
      simp only [trunc, Poly.eval, units]
      grind
    | succ a =>
      obtain ⟨t, ht, ht'⟩ := ih (a+1)
      obtain ⟨u, hu, hu'⟩ := ih a
      refine ⟨t + z i * u, ht.add ((hz i).mul hu), ?_⟩
      simp only [trunc, Poly.eval, units, ht', hu']
      rw [Rat.pow_succ 2 (a+1)]
      grind

def term (z : ι → Rat) (v : Int) (is : List ι) : Rat :=
  (2 : Rat)^v * units z is

def approx (v : Int) (is : List ι) : Poly ι :=
  if v ≤ 0 then .mul (.c ((2 : Rat)^v)) (trunc is (-v).toNat) else .c 0

theorem approx_agrees (z : ι → Rat) (hz : ∀ i, Local (z i)) (v : Int) (is : List ι) :
    Agree ((approx v is).eval z) (term z v is) := by
  unfold approx term
  split
  next hv =>
    obtain ⟨t, ht, h⟩ := trunc_error z hz is (-v).toNat
    refine ⟨t, ht, ?_⟩
    have he : (2 : Rat)^v * (2 : Rat)^((-v).toNat + 1) = 2 := by
      rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
        show v + (((-v).toNat + 1 : Nat) : Int) = 1 by omega, Rat.zpow_one]
    simp only [Poly.eval, h]
    rw [Rat.mul_add, ←Rat.mul_assoc, he]
  next hv =>
    have h1 : (2 : Rat)^v = 2 * (2 : Rat)^(v-1) := by
      have hf := Rat.zpow_add (q := (2 : Rat)) (by decide) 1 (v-1)
      rw [Rat.zpow_one, show 1 + (v - 1) = v by omega] at hf
      exact hf
    refine ⟨(-1) * ((2 : Rat)^(v-1) * units z is), (Local.int (-1)).mul
      ((Local.two.zpow (v-1) (by omega)).mul (units_local z hz is)), ?_⟩
    simp only [Poly.eval, h1]
    grind

theorem approx_wdeg (w : ι → Nat) (v : Int) (is : List ι) (D : Nat)
    (h : ∀ i ∈ is, w i * (-v).toNat ≤ D) :
    (approx v is).wdeg w ≤ D := by
  unfold approx
  split
  next =>
    simp only [Poly.wdeg, Nat.zero_add]
    by_cases ha : (-v).toNat = 0
    · have hz : (trunc is 0).wdeg w = 0 := by cases is <;> rfl
      simp [ha, hz]
    · exact Nat.le_trans (trunc_degree w is _ (D / (-v).toNat)
        (fun i hi => (Nat.le_div_iff_mul_le (by omega)).mpr (h i hi)))
          (Nat.mul_div_le D _)
  next => exact Nat.zero_le _

/-- Occurrences remain separate, including repeated parameters. -/
inductive Expr (ι : Type) where
  | leaf (i : ι)
  | add (x y : Expr ι)
  | mul (x y : Expr ι)

def Expr.eval (f : ι → Rat) : Expr ι → Rat
  | .leaf i => f i
  | .add x y => x.eval f + y.eval f
  | .mul x y => x.eval f * y.eval f

def Expr.minimum (m : ι → Int) : Expr ι → Int
  | .leaf i => m i
  | .add x y => min (x.minimum m) (y.minimum m)
  | .mul x y => x.minimum m + y.minimum m

inductive Trace : Expr ι → Type where
  | leaf (i : ι) : Trace (.leaf i)
  | left {x y : Expr ι} (t : Trace x) : Trace (.add x y)
  | right {x y : Expr ι} (t : Trace y) : Trace (.add x y)
  | fork {x y : Expr ι} (s : Trace x) (t : Trace y) : Trace (.mul x y)

variable {x y : Expr ι}

def Trace.occs : {x : Expr ι} → Trace x → List ι
  | _, .leaf i => [i]
  | _, .left t => t.occs
  | _, .right t => t.occs
  | _, .fork s t => s.occs ++ t.occs

def mass (m : ι → Int) : List ι → Int
  | [] => 0
  | i :: is => m i + mass m is

theorem mass_append (m : ι → Int) (is js : List ι) :
    mass m (is ++ js) = mass m is + mass m js := by
  induction is with
  | nil => simp [mass]
  | cons i is ih => simp only [List.cons_append, mass, ih]; omega

def gapL (m : ι → Int) (x y : Expr ι) : Int :=
  x.minimum m - min (x.minimum m) (y.minimum m)

def gapR (m : ι → Int) (x y : Expr ι) : Int :=
  y.minimum m - min (x.minimum m) (y.minimum m)

/-- Cumulative slacks. Each choice contributes the difference between
the best term using that branch and the best unrestricted term there. -/
def Trace.slack (m : ι → Int) : {x : Expr ι} → Trace x → Int
  | _, .leaf _ => 0
  | _, @Trace.left _ x y t => gapL m x y + t.slack m
  | _, @Trace.right _ x y t => gapR m x y + t.slack m
  | _, .fork s t => s.slack m + t.slack m

theorem Trace.slack_nonneg (m : ι → Int) (t : Trace x) : 0 ≤ t.slack m := by
  induction t <;> simp only [slack, gapL, gapR] <;> omega

theorem Trace.telescope (m : ι → Int) (t : Trace x) :
    mass m t.occs = x.minimum m + t.slack m := by
  induction t <;> simp only [occs, mass_append, mass, Expr.minimum, slack, gapL, gapR] <;> omega

theorem Expr.attains (m : ι → Int) (x : Expr ι) :
    ∃ t : Trace x, t.slack m = 0 := by
  induction x with
  | leaf i => exact ⟨.leaf i, rfl⟩
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    by_cases h : x.minimum m ≤ y.minimum m
    · exact ⟨.left s, by simp only [Trace.slack, gapL, hs]; omega⟩
    · exact ⟨.right t, by simp only [Trace.slack, gapR, ht]; omega⟩
  | mul x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨.fork s t, by simp [Trace.slack, hs, ht]⟩

theorem Expr.minimum_spec (m : ι → Int) (x : Expr ι) :
    (∀ t : Trace x, x.minimum m ≤ mass m t.occs) ∧
    (∃ t : Trace x, x.minimum m = mass m t.occs) := by
  obtain ⟨s, hs⟩ := x.attains m
  constructor
  · intro t; rw [t.telescope m]; have := t.slack_nonneg m; omega
  · exact ⟨s, by rw [s.telescope m, hs]; omega⟩

def Expr.traces : (x : Expr ι) → List (Trace x)
  | .leaf i => [.leaf i]
  | .add x y => x.traces.map Trace.left ++ y.traces.map Trace.right
  | .mul x y => x.traces.flatMap fun s => y.traces.map fun t => .fork s t

theorem Trace.mem (t : Trace x) : t ∈ x.traces := by
  induction t with
  | leaf i => simp [Expr.traces]
  | left t ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ih, rfl⟩)
  | right t ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ih, rfl⟩)
  | fork s t hs ht =>
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨t, ht, rfl⟩⟩

def product (f : ι → Rat) : List ι → Rat
  | [] => 1
  | i::is => f i * product f is

theorem product_append (f : ι → Rat) (is js : List ι) :
    product f (is ++ js) = product f is * product f js := by
  induction is with
  | nil => simp [product, Rat.one_mul]
  | cons i is ih => simp [product, ih, Rat.mul_assoc]

theorem product_local (f : ι → Rat) (hf : ∀ i, Local (f i)) (is : List ι) :
    Local (product f is) := by
  induction is with
  | nil => exact Local.one
  | cons i is ih => exact (hf i).mul ih

theorem product_formula (m : ι → Int) (z u : ι → Rat) (is : List ι) :
    product (fun i => u i * ((2 : Rat)^(m i) * (1 + 2*z i))) is =
      product u is * term z (mass m is) is := by
  unfold term
  induction is with
  | nil => simp [product, mass, units, Rat.zpow_zero]
  | cons i is ih =>
    simp only [product, mass, units, ih, Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
    grind

variable {α β : Type}

def sum (f : α → Rat) : List α → Rat
  | [] => 0
  | a::as => f a + sum f as

theorem sum_map (f : β → Rat) (g : α → β) (as : List α) :
    sum f (as.map g) = sum (fun a => f (g a)) as := by
  induction as <;> simp [sum, *]

theorem sum_append (f : α → Rat) (as bs : List α) :
    sum f (as ++ bs) = sum f as + sum f bs := by
  induction as <;> simp [sum, *, Rat.zero_add, Rat.add_assoc]

theorem sum_factor (f : α → Rat) (as : List α) (x : Rat) :
    sum (fun i => x * f i) as = x * sum f as := by
  induction as <;> simp [sum, *, Rat.mul_add, Rat.mul_zero]

theorem sum_cartesian (f : α → Rat) (g : β → Rat) (as : List α) (bs : List β)
    (k : α → β → ι) (h : ι → Rat) (e : ∀ a b, h (k a b) = f a * g b) :
    sum h (as.flatMap (fun a => bs.map (k a))) = sum f as * sum g bs := by
  induction as with
  | nil => simp [sum, Rat.zero_mul]
  | cons a as ih =>
    rw [List.flatMap_cons, sum_append, ih, sum_map]
    simp only [e, sum, sum_factor, Rat.add_mul]

theorem Expr.expand (x : Expr ι) (f : ι → Rat) :
    x.eval f = sum (fun t : Trace x => product f t.occs) x.traces := by
  induction x with
  | leaf i => simp [eval, traces, sum, Trace.occs, product, Rat.mul_one, Rat.add_zero]
  | add x y hx hy =>
    rw [eval, hx, hy, traces, sum_append, sum_map, sum_map]
    rfl
  | mul x y hx hy =>
    rw [eval, hx, hy, traces]
    exact (sum_cartesian _ _ _ _ Trace.fork _ (fun s t => product_append f s.occs t.occs)).symm

def psum (f : α → Poly ι) : List α → Poly ι
  | [] => .c 0
  | i::is => .add (f i) (psum f is)

theorem psum_agree (as : List α) (f : α → Poly ι) (g : α → Rat)
    (z : ι → Rat) (h : ∀ i, Agree ((f i).eval z) (g i)) :
    Agree ((psum f as).eval z) (sum g as) := by
  induction as with
  | nil => exact Agree.refl 0
  | cons i is ih => exact (h i).add ih

theorem psum_wdeg (as : List α) (f : α → Poly ι) (w : ι → Nat) (D : Nat)
    (h : ∀ i, (f i).wdeg w ≤ D) : (psum f as).wdeg w ≤ D := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons i is ih => exact Nat.max_le.mpr ⟨h i, ih⟩

/-- The polynomial compiled from the minimum and the individual slacks.
The natural parameters of the resulting polynomial are the local unit digits. -/
def Expr.compile (x : Expr ι) (m : ι → Int) (u : ι → Rat) : Poly ι :=
  psum (fun t : Trace x =>
    .mul (.c (product u t.occs)) (approx (x.minimum m + t.slack m) t.occs)) x.traces

theorem Expr.compile_agrees (x : Expr ι) (m : ι → Int) (z u : ι → Rat)
    (hz : ∀ i, Local (z i)) (hu : ∀ i, Local (u i)) :
    Agree ((x.compile m u).eval z)
      (x.eval (fun i => u i * ((2 : Rat)^(m i) * (1 + 2*z i)))) := by
  rw [expand]
  apply psum_agree
  intro t
  rw [product_formula, t.telescope m]
  exact (approx_agrees z hz _ _).scale (product_local u hu t.occs)

theorem Expr.compile_wdeg (x : Expr ι) (m : ι → Int) (u : ι → Rat)
    (w : ι → Nat) (D : Nat)
    (h : ∀ t : Trace x, ∀ i ∈ t.occs, w i * (-mass m t.occs).toNat ≤ D) :
    (x.compile m u).wdeg w ≤ D := by
  apply psum_wdeg
  intro t
  simp only [Poly.wdeg, Nat.zero_add, ← t.telescope m]
  exact approx_wdeg _ _ _ _ (h t)

theorem Expr.compile_degree (x : Expr ι) (m : ι → Int) (u : ι → Rat)
    (r : Nat) (h : -(r : Int) ≤ x.minimum m) :
    (x.compile m u).wdeg (fun _ => 1) ≤ r := by
  apply compile_wdeg
  intro t i _
  have ht := (x.minimum_spec m).1 t
  simp only [Nat.one_mul]
  omega

/-- Agreement of two records at a cutoff r. Gaps above r are represented
by the one sentinel r+1. The minima are only needed at the root. -/
def Expr.SameGaps (m n : ι → Int) (r : Nat) : Expr ι → Prop
  | .leaf _ => True
  | .add x y =>
      min (gapL m x y) (r+1 : Int) = min (gapL n x y) (r+1 : Int) ∧
      min (gapR m x y) (r+1 : Int) = min (gapR n x y) (r+1 : Int) ∧
      x.SameGaps m n r ∧ y.SameGaps m n r
  | .mul x y => x.SameGaps m n r ∧ y.SameGaps m n r

theorem clipped_sum {a b c d R : Int} (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : min a R = min c R) (h₂ : min b R = min d R) :
    min (a + b) R = min (c + d) R := by omega

theorem Trace.slack_clip (m n : ι → Int) (r : Nat) (t : Trace x)
    (h : x.SameGaps m n r) :
    min (t.slack m) (r+1 : Int) = min (t.slack n) (r+1 : Int) := by
  induction t with
  | leaf _ => rfl
  | @left x y t ih =>
    rw [Expr.SameGaps] at h
    exact clipped_sum (by unfold gapL; omega) (t.slack_nonneg m)
      (by unfold gapL; omega) (t.slack_nonneg n) h.1 (ih h.2.2.1)
  | @right x y t ih =>
    rw [Expr.SameGaps] at h
    exact clipped_sum (by unfold gapR; omega) (t.slack_nonneg m)
      (by unfold gapR; omega) (t.slack_nonneg n) h.2.1 (ih h.2.2.2)
  | fork s t ih jh =>
    rw [Expr.SameGaps] at h
    exact clipped_sum (s.slack_nonneg m) (t.slack_nonneg m)
      (s.slack_nonneg n) (t.slack_nonneg n) (ih h.1) (jh h.2)

theorem Expr.compile_record (x : Expr ι) (m n : ι → Int) (r : Nat)
    (u : ι → Rat) (h : x.SameGaps m n r)
    (hm : -(r : Int) ≤ x.minimum m) (he : x.minimum m = x.minimum n) :
    x.compile m u = x.compile n u := by
  unfold compile
  apply congrArg (fun f => psum f x.traces)
  funext t
  have ht := t.slack_clip m n r h
  by_cases h' : t.slack m = t.slack n
  · rw [he, h']
  · have h₁ : ¬ (x.minimum m + t.slack m ≤ 0) := by omega
    have h₂ : ¬ (x.minimum n + t.slack n ≤ 0) := by omega
    simp only [approx, if_neg h₁, if_neg h₂]

/-- Decode all relevant local slacks from a residue and a tightness flag.
The residue is shifted by τ so the comparison is between nonnegative numbers. -/
def decode (τ s : Int) (tight : Bool) : Option Int :=
  if tight && decide (s ≤ τ) then some (s - τ) else none

theorem decode_spec (d τ L : Int) (h : -τ ≤ d) (hL : τ < L) :
    decode τ ((d + τ) % L) (decide (d + τ = (d + τ) % L)) =
      if d ≤ 0 then some d else none := by
  by_cases h₀ : d ≤ 0
  · rw [Int.emod_eq_of_lt (by omega : 0 ≤ d + τ) (by omega : d + τ < L)]
    simp [decode, h₀, show d + τ ≤ τ by omega]
  · by_cases h₁ : d + τ = (d + τ) % L
    · have h₂ : ¬ (d + τ) % L ≤ τ := by omega
      simp [decode, h₀, h₂]
    · simp [decode, h₀, h₁]

/-- The residue record from Section 9.3. The left minimiser bit suffices at
a binary sum. Both tightness bits are relative to nonnegative residues. -/
def Expr.Record (m n : ι → Int) (B : Int) : Expr ι → Prop
  | .leaf i => m i % B = n i % B
  | .mul x y => x.Record m n B ∧ y.Record m n B
  | .add x y =>
    x.Record m n B ∧ y.Record m n B ∧
    (x.minimum m ≤ y.minimum m ↔ x.minimum n ≤ y.minimum n) ∧
    (gapL m x y = gapL m x y % B ↔ gapL n x y = gapL n x y % B) ∧
    (gapR m x y = gapR m x y % B ↔ gapR n x y = gapR n x y % B)

theorem Expr.record_minimum {m n : ι → Int} {B : Int}
    (x : Expr ι) (h : x.Record m n B) : x.minimum m % B = x.minimum n % B := by
  induction x with
  | leaf _ => exact h
  | mul x y ih jh =>
    simp only [Record] at h
    simp only [minimum]
    rw [Int.add_emod, Int.add_emod (x.minimum n), ih h.1, jh h.2]
  | add x y ih jh =>
    simp only [Record] at h
    simp only [minimum]
    by_cases h₁ : x.minimum m ≤ y.minimum m
    · rw [Int.min_eq_left h₁, Int.min_eq_left (h.2.2.1.mp h₁), ih h.1]
    · have h₂ := mt h.2.2.1.mpr h₁
      rw [Int.min_eq_right (by omega : y.minimum m ≤ x.minimum m),
        Int.min_eq_right (by omega : y.minimum n ≤ x.minimum n), jh h.2.1]

theorem gap_clip_of_tight {a b R B : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : R ≤ B)
    (hr : a % B = b % B) (ht : a = a % B ↔ b = b % B) :
    min a R = min b R := by
  by_cases h : a = a % B
  · have := ht.mp h
    omega
  · have h' := mt ht.mpr h
    have ha' : B ≤ a := by
      apply Int.le_of_not_gt; intro hc
      exact h (Int.emod_eq_of_lt ha hc).symm
    have hb' : B ≤ b := by
      apply Int.le_of_not_gt; intro hc
      exact h' (Int.emod_eq_of_lt hb hc).symm
    omega

theorem Expr.record_gaps {m n : ι → Int} {B : Int} {r : Nat}
    (x : Expr ι) (hl : (r : Int) < B) (h : x.Record m n B) : x.SameGaps m n r := by
  induction x with
  | leaf _ => trivial
  | mul x y ih jh =>
    rw [Record] at h
    exact ⟨ih h.1, jh h.2⟩
  | add x y ih jh =>
    have hm := (Expr.add x y).record_minimum h
    simp only [minimum] at hm
    rw [Record] at h
    refine ⟨?_, ?_, ih h.1, jh h.2.1⟩
    · apply gap_clip_of_tight (by unfold gapL; omega) (by unfold gapL; omega)
        (by omega : (r+1 : Int) ≤ B) _ h.2.2.2.1
      unfold gapL
      rw [Int.sub_emod, Int.sub_emod (x.minimum n), x.record_minimum h.1, hm]
    · apply gap_clip_of_tight (by unfold gapR; omega) (by unfold gapR; omega)
        (by omega : (r+1 : Int) ≤ B) _ h.2.2.2.2
      unfold gapR
      rw [Int.sub_emod, Int.sub_emod (y.minimum n), y.record_minimum h.2.1, hm]

theorem Expr.compile_of_record {m n : ι → Int} {B : Int} {r : Nat}
    (x : Expr ι) (u : ι → Rat) (hl : (r : Int) < B) (h : x.Record m n B)
    (hm : -(r : Int) ≤ x.minimum m) (hm' : x.minimum m ≤ 0)
    (hn : -(r : Int) ≤ x.minimum n) (hn' : x.minimum n ≤ 0) :
    x.compile m u = x.compile n u := by
  apply x.compile_record m n r u (x.record_gaps hl h) hm
  have hr : (x.minimum m + r) % B = (x.minimum n + r) % B := by
    rw [Int.add_emod, Int.add_emod (x.minimum n), x.record_minimum h]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ x.minimum m + r) (by omega),
    Int.emod_eq_of_lt (by omega : 0 ≤ x.minimum n + r) (by omega)] at hr
  omega

theorem int_extract (n : Int) (hn : n ≠ 0) :
    ∃ (k a : Int), a % 2 = 1 ∧ (n : Rat) = 2 ^ k * (a : Rat) := by
  by_cases h : n % 2 = 1
  · exact ⟨0, n, h, by simp⟩
  · obtain ⟨k, a, ha, hw⟩ := int_extract (n / 2) (by omega)
    refine ⟨1 + k, a, ha, ?_⟩
    rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_one,
      Rat.mul_assoc, ← hw, ← Rat.intCast_ofNat, ← Rat.intCast_mul, Rat.intCast_inj]
    omega
termination_by n.natAbs
decreasing_by omega

/-- Extraction also holds for negative rationals and fractional units. -/
theorem rat_extract (q : Rat) (hq : q ≠ 0) :
    ∃ (m : Int) (z : Rat), Local z ∧ q = 2 ^ m * (1 + 2*z) := by
  have hd : (q.den : Int) ≠ 0 := by have := q.den_nz; omega
  have hdq : ((q.den : Int) : Rat) ≠ 0 := mt Rat.intCast_eq_zero_iff.mp hd
  have hn : q.num ≠ 0 := by
    intro hp
    have := Rat.num_divInt_den q
    rw [hp, Rat.zero_divInt] at this
    exact hq this.symm
  have hq' : q * ((q.den : Int) : Rat) = (q.num : Rat) := by
    have h := Rat.num_divInt_den q
    rw [Rat.divInt_eq_div] at h
    exact (congrArg (fun w => w * ((q.den : Int) : Rat)) h.symm).trans (Rat.div_mul_cancel hdq)
  obtain ⟨k, a, ha, hk⟩ := int_extract q.num hn
  obtain ⟨l, b, hb, hl⟩ := int_extract q.den hd
  let t := (a-b)/2
  let z : Rat := (t : Rat) / (b : Rat)
  have hzb : z * (b : Rat) = (t : Rat) :=
    Rat.div_mul_cancel (mt Rat.intCast_eq_zero_iff.mp (by omega : b ≠ 0))
  have hunit : (1 + 2*z) * (b : Rat) = (a : Rat) := by
    rw [Rat.add_mul, Rat.one_mul, Rat.mul_assoc, hzb, ← Rat.intCast_ofNat,
      ← Rat.intCast_mul, ← Rat.intCast_add, Rat.intCast_inj]
    dsimp [t]
    omega
  refine ⟨k-l, z, ⟨t,b,hb,hzb⟩, ?_⟩
  have hpow : (2 : Rat)^(k-l) * 2^l = 2^k := by
    rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Int.sub_add_cancel]
  have he : q * ((q.den : Int) : Rat) = 2^(k-l) * (1 + 2*z) * ((q.den : Int) : Rat) := by
    rw [hq', hk, hl, ← hpow, ← hunit]
    grind
  have hc := congrArg (fun w => w * ((q.den : Int) : Rat)⁻¹) he
  simpa only [Rat.mul_assoc, Rat.mul_inv_cancel _ hdq, Rat.mul_one] using hc

theorem unit_odd (z : Rat) (hz : Local z) (a : Rat) (ha : Local a) :
    1 + 2*z ≠ 2*a := by
  intro h
  have h' : Agree ((1 : Int) : Rat) ((0 : Int) : Rat) := by
    refine ⟨a + (-1 : Int) * z, ha.add ((Local.int (-1)).mul hz), ?_⟩
    simp only [Rat.intCast_zero, Rat.intCast_one, Rat.intCast_neg]
    grind
  exact absurd h'.parity (by decide)

theorem unit_separation {m n : Int} {x y : Rat}
    (hx : Local x) (hy : Local y) (h : m < n) :
    (2 : Rat)^m * (1 + 2*x) ≠ 2^n * (1 + 2*y) := by
  intro e
  have he := congrArg (fun w => (2 : Rat)^(-m) * w) e
  dsimp only at he
  rw [← Rat.mul_assoc, ← Rat.mul_assoc _ _ (1 + 2*y),
    ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
    ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
    show -m + m = 0 by omega, Rat.zpow_zero, Rat.one_mul,
    show -m + n = 1 + (-m + n - 1) by omega,
    Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_one,
    Rat.mul_assoc] at he
  exact unit_odd x hx _
    ((Local.two.zpow _ (by omega)).mul (Local.one.add (Local.two.mul hy))) he

theorem valuation_unique {m n : Int} {x y : Rat}
    (hx : Local x) (hy : Local y)
    (e : (2 : Rat)^m * (1 + 2*x) = 2^n * (1 + 2*y)) : m = n := by
  have h₁ : ¬ m < n := fun h => unit_separation hx hy h e
  have h₂ : ¬ n < m := fun h => unit_separation hy hx h e.symm
  omega

/-- The valuation and unit digits are selected once across all inputs.
This also covers zero leaves using the fixed support mask. -/
def support (f : ι → Rat) (i : ι) : Rat := if f i = 0 then 0 else 1

theorem decompose (f : ι → Rat) :
    ∃ (m : ι → Int) (z : ι → Rat), (∀ i, Local (z i)) ∧
      ∀ i, f i = support f i * ((2 : Rat)^(m i) * (1 + 2*z i)) := by
  have h : ∀ i, ∃ (v : Int) (w : Rat), Local w ∧
      f i = support f i * ((2 : Rat)^v * (1 + 2*w)) := by
    intro i
    by_cases hi : f i = 0
    · exact ⟨0,0,Local.zero,by simp [support, hi]⟩
    · obtain ⟨v,w,hw,he⟩ := rat_extract _ hi
      exact ⟨v,w,hw, by simpa only [support, if_neg hi, Rat.one_mul] using he⟩
  let m := fun i => Classical.choose (h i)
  have h' := fun i => Classical.choose_spec (h i)
  exact ⟨m, fun i => Classical.choose (h' i),
    fun i => (Classical.choose_spec (h' i)).1,
    fun i => (Classical.choose_spec (h' i)).2⟩

theorem Expr.masked_polynomials (x : Expr ι) (f : ι → Rat) :
    ∃ (m : ι → Int) (z : ι → Rat), (∀ i, Local (z i)) ∧
      (∀ i, f i = support f i * ((2 : Rat)^(m i) * (1 + 2*z i))) ∧
      ∀ u : ι → Rat, (∀ i, Local (u i)) →
      Agree ((x.compile m (fun i => u i * support f i)).eval z)
        (x.eval (fun i => u i * f i)) := by
  obtain ⟨m,z,hz,hf⟩ := decompose f
  refine ⟨m,z,hz,hf,?_⟩
  intro u hu
  have hs (i : ι) : Local (support f i) := by
    unfold support
    split
    · exact Local.zero
    · exact Local.one
  have he : (fun i => u i * f i) =
      (fun i => u i * support f i * ((2 : Rat)^(m i) * (1 + 2*z i))) := by
    funext i
    exact (congrArg (fun w => u i * w) (hf i)).trans (Rat.mul_assoc _ _ _).symm
  rw [he]
  exact x.compile_agrees _ _ _ hz (fun i => (hu i).mul (hs i))

/-- The dyadic grid is imposed on the sum, not on its individual terms. -/
def Grid (b : Nat) (q : Rat) : Prop := ∃ n : Int, (2 : Rat)^b * q = (n : Rat)

theorem Local.int_of_grid {q : Rat} (hq : Local q) (b : Nat) (hg : Grid b q) :
    ∃ n : Int, q = (n : Rat) := by
  induction b with
  | zero => simpa only [Grid, Rat.pow_zero, Rat.one_mul] using hg
  | succ b ih =>
    obtain ⟨n,hn⟩ := hg
    have h : Agree (n : Rat) ((0 : Int) : Rat) := by
      refine ⟨2^b*q, (Local.two.pow b).mul hq, ?_⟩
      rw [← hn, Rat.pow_succ, Rat.intCast_zero]
      grind
    have he := h.parity
    apply ih
    refine ⟨n/2, ?_⟩
    have he' : (n : Rat) = 2 * ((n/2 : Int) : Rat) := by
      rw [← Rat.intCast_ofNat, ← Rat.intCast_mul, Rat.intCast_inj]
      omega
    rw [Rat.pow_succ] at hn
    have ht : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by decide)
    grind

theorem Grid.reduce {q : Rat} {b r : Nat} (hg : Grid b q)
    (hr : Local ((2 : Rat)^r * q)) : Grid (min b r) q := by
  by_cases h : b ≤ r
  · rwa [Nat.min_eq_left h]
  rw [Nat.min_eq_right (by omega : r ≤ b)]
  apply hr.int_of_grid (b-r)
  obtain ⟨n,hn⟩ := hg
  refine ⟨n,?_⟩
  rw [← Rat.mul_assoc, ← Rat.zpow_natCast, ← Rat.zpow_natCast _ r,
    ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
    show ((b-r : Nat) : Int) + r = (b : Int) by omega, Rat.zpow_natCast, hn]

theorem sum_local (f : α → Rat) (as : List α) (h : ∀ i, Local (f i)) :
    Local (sum f as) := by
  induction as with
  | nil => exact Local.zero
  | cons i _ ih => exact (h i).add ih

theorem Expr.depth_local (x : Expr ι) (m : ι → Int) (u z : ι → Rat) (r : Nat)
    (hu : ∀ i, Local (u i)) (hz : ∀ i, Local (z i)) (hr : -(r : Int) ≤ x.minimum m) :
    Local ((2 : Rat)^r * x.eval (fun i => u i * (2^(m i) * (1 + 2*z i)))) := by
  rw [expand, ← sum_factor]
  apply sum_local
  intro t
  rw [product_formula]
  unfold term
  have hmin := (x.minimum_spec m).1 t
  rw [← Rat.zpow_natCast, ← Rat.mul_assoc, Rat.mul_comm _ (product u t.occs),
    Rat.mul_assoc, ← Rat.mul_assoc _ _ (units z _),
    ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  exact (product_local u hu _).mul
    ((Local.two.zpow _ (by omega)).mul (units_local z hz _))

/-- Pointwise effective precision and integral-at-two polynomial evaluations
from the expansion depth, even when the permitted grid is finer. -/
theorem Expr.effective_grid (x : Expr ι) (m : ι → Int) (u z : ι → Rat) (b r : Nat)
    (hu : ∀ i, Local (u i)) (hz : ∀ i, Local (z i)) (hr : -(r : Int) ≤ x.minimum m)
    (hg : Grid b (x.eval (fun i => u i * (2^(m i) * (1 + 2*z i))))) :
    Grid (min b r) (x.eval (fun i => u i * (2^(m i) * (1 + 2*z i)))) ∧
    Local ((2 : Rat)^(min b r) * (x.compile m u).eval z) := by
  have he := hg.reduce (x.depth_local m u z r hu hz hr)
  refine ⟨he, ?_⟩
  apply ((x.compile_agrees m z u hz hu).scale (Local.two.pow (min b r))).local_of
  obtain ⟨n,hn⟩ := he
  rw [hn]
  exact Local.int _

/-- Ties at a half-integer are rounded upwards. -/
def roundedParity (q : Rat) : Int := (q + 1/2).floor % 2

theorem round_shift (q : Rat) (n : Int) :
    (q + (n : Rat)).floor = q.floor + n := by
  have h₁ : q.floor + n ≤ (q + (n : Rat)).floor := by
    rw [Rat.le_floor_iff, Rat.intCast_add]
    have := Rat.floor_le q
    grind
  have h₂ : (q + (n : Rat)).floor < q.floor + n + 1 := by
    rw [Rat.floor_lt_iff, Rat.intCast_add, Rat.intCast_add]
    have h := Rat.lt_floor_add_one q
    rw [Rat.intCast_add] at h
    grind
  omega

theorem Agree.symm {p q : Rat} (h : Agree p q) : Agree q p := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨-1 * e, (Local.int (-1)).mul he, by grind⟩

theorem Agree.trans {p q r : Rat} (h : Agree p q) (k : Agree q r) : Agree p r := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨f, hf, k⟩ := k
  exact ⟨e+f, he.add hf, by grind⟩

theorem Agree.rounded {p q : Rat} {b : Nat} (h : Agree p q)
    (hp : Grid b p) (hq : Grid b q) : roundedParity p = roundedParity q := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨m,hm⟩ := hq
  obtain ⟨e,he,heq⟩ := h
  have hg : Grid (b+1) e := by
    refine ⟨n-m,?_⟩
    rw [Rat.pow_succ, Rat.intCast_sub, ← hn, ← hm, heq]
    grind
  obtain ⟨i,hi⟩ := he.int_of_grid _ hg
  have ht : p + 1/2 = (q + 1/2) + ((2*i : Int) : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_ofNat]
    grind
  unfold roundedParity
  rw [ht, round_shift]
  omega

/-- On dyadic outputs a common value of the truncation already determines
the rounded bit. The truncation itself need not be dyadic. -/
theorem Expr.rounded_congruence {x y : Expr ι} {m n : ι → Int} {u v z t : ι → Rat}
    (hu : ∀ i, Local (u i)) (hv : ∀ i, Local (v i))
    (hz : ∀ i, Local (z i)) (ht : ∀ i, Local (t i)) (b : Nat)
    (hx : Grid b (x.eval (fun i => u i * (2^(m i) * (1 + 2*z i)))))
    (hy : Grid b (y.eval (fun i => v i * (2^(n i) * (1 + 2*t i)))))
    (he : (x.compile m u).eval z = (y.compile n v).eval t) :
    roundedParity (x.eval (fun i => u i * (2^(m i) * (1 + 2*z i)))) =
      roundedParity (y.eval (fun i => v i * (2^(n i) * (1 + 2*t i)))) := by
  have h := x.compile_agrees m z u hz hu
  rw [he] at h
  exact (h.symm.trans (y.compile_agrees n t v ht hv)).rounded hx hy

end TensorLimits.Depth
