import Std

/-!
# Integral lifts and the cost of modular computation, Section 11

Register circuits with four gates, fraction clearing and local quotient accuracy.
An input consists of a rational valuation of all initially available registers.
The semantics allows shared registers, including in-place updates.
-/

namespace TensorLimits.Division

inductive Op where
  | add | sub | mul | div

def Op.eval : Op → Rat → Rat → Rat
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

structure Step where
  op : Op
  dst : Nat
  left : Nat
  right : Nat

abbrev Reg (α : Type) := Nat → α
abbrev Pair := Rat × Rat

def put {α : Type} (v : Reg α) (i : Nat) (a : α) : Reg α :=
  fun k => if k = i then a else v k

def Step.apply (s : Step) (v : Reg Rat) : Reg Rat :=
  put v s.dst (s.op.eval (v s.left) (v s.right))

def Legal : List Step → Reg Rat → Prop
  | [], _ => True
  | s :: ss, v => (s.op = .div → v s.right ≠ 0) ∧ Legal ss (s.apply v)

def run : List Step → Reg Rat → Reg Rat
  | [], v => v
  | s :: ss, v => run ss (s.apply v)

/-- Internal syntax for a division-free gate block referencing only the
two input pairs. The two final results are written simultaneously. -/
inductive F where
  | ln | ld | rn | rd
  | add (x y : F) | sub (x y : F) | mul (x y : F)

def F.eval (a b : Pair) : F → Rat
  | .ln => a.1
  | .ld => a.2
  | .rn => b.1
  | .rd => b.2
  | .add x y => eval a b x + eval a b y
  | .sub x y => eval a b x - eval a b y
  | .mul x y => eval a b x * eval a b y

def F.cost : F → Nat
  | .ln | .ld | .rn | .rd => 0
  | .add x y | .sub x y | .mul x y => 1 + cost x + cost y

def Op.clear : Op → F × F
  | .add => (.add (.mul .ln .rd) (.mul .rn .ld), .mul .ld .rd)
  | .sub => (.sub (.mul .ln .rd) (.mul .rn .ld), .mul .ld .rd)
  | .mul => (.mul .ln .rn, .mul .ld .rd)
  | .div => (.mul .ln .rd, .mul .ld .rn)

def clearCost : List Step → Nat
  | [] => 0
  | s :: ss => s.op.clear.1.cost + s.op.clear.2.cost + clearCost ss

theorem clearCost_le (ss : List Step) : clearCost ss ≤ 4 * ss.length := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    have h : s.op.clear.1.cost + s.op.clear.2.cost ≤ 4 := by
      cases s.op <;> decide
    rw [clearCost, List.length_cons]
    omega

def Op.lift (op : Op) (a b : Pair) : Pair :=
  (op.clear.1.eval a b, op.clear.2.eval a b)

def cleared : List Step → Reg Pair → Reg Pair
  | [], v => v
  | s :: ss, v =>
    cleared ss (put v s.dst (s.op.lift (v s.left) (v s.right)))

def Represents (v : Pair) (x : Rat) : Prop := v.2 ≠ 0 ∧ v.1 / v.2 = x

theorem Op.lift_correct {v w : Pair} {x y : Rat} (op : Op)
    (hx : Represents v x) (hy : Represents w y) (h : op = .div → y ≠ 0) :
    Represents (op.lift v w) (op.eval x y) := by
  obtain ⟨a,b⟩ := v
  obtain ⟨c,d⟩ := w
  obtain ⟨hb, rfl⟩ := hx
  obtain ⟨hd, rfl⟩ := hy
  cases op <;> simp only [Represents, Op.lift, Op.clear, F.eval, Op.eval] at * <;> grind

theorem cleared_correct (ss : List Step) (v : Reg Rat) (a : Reg Pair)
    (h : Legal ss v) (ha : ∀ i, Represents (a i) (v i)) :
    ∀ i, Represents (cleared ss a i) (run ss v i) := by
  induction ss generalizing v a with
  | nil => exact ha
  | cons s ss ih =>
    obtain ⟨hs, hss⟩ := h
    apply ih _ _ hss
    intro i
    by_cases hi : i = s.dst
    · simp only [put, Step.apply, if_pos hi]
      exact s.op.lift_correct (ha _) (ha _) hs
    · simp only [put, Step.apply, if_neg hi]
      exact ha i

theorem clear_circuit (ss : List Step) (v : Reg Rat) (h : Legal ss v) (i : Nat) :
    clearCost ss ≤ 4 * ss.length ∧
    Represents (cleared ss (fun j => (v j, 1)) i) (run ss v i) := by
  refine ⟨clearCost_le ss, cleared_correct ss v _ h ?_ i⟩
  intro j
  simp [Represents]; grind

/-- An integer prime described directly by the divisibility property.
Only this elementary version of primality is required. -/
structure Prime where
  val : Int
  gtOne : 1 < val
  factor : ∀ a b : Int, val ∣ a * b → val ∣ a ∨ val ∣ b

def two : Prime where
  val := 2
  gtOne := by decide
  factor := by
    intro a b
    simp only [Int.dvd_iff_emod_eq_zero, Int.mul_emod a b]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb]

def base (p : Prime) : Rat := (p.val : Rat)

theorem base_ne (p : Prime) : base p ≠ 0 := by
  intro h
  have h0 : p.val = 0 := Rat.intCast_inj.mp (by simpa [base] using h)
  have h1 := p.gtOne
  omega

theorem pow_sum (x : Rat) (a b : Nat) : x^(a+b) = x^a*x^b := by
  induction b with
  | zero => simp
  | succ n ih => rw [←Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem pow_ne (p : Prime) (r : Nat) : base p ^ r ≠ 0 := by
  have h := base_ne p
  induction r with
  | zero => simp
  | succ r ih => rw [Rat.pow_succ]; grind

def Local (p : Prime) (x : Rat) : Prop :=
  ∃ a b : Int, ¬ p.val ∣ b ∧ x * b = a

def UnitAt (p : Prime) (x : Rat) : Prop :=
  ∃ a b : Int, ¬ p.val ∣ a ∧ ¬ p.val ∣ b ∧ x * b = a

def Deep (p : Prime) (k : Nat) (x : Rat) : Prop :=
  ∃ y, Local p y ∧ x = base p ^ k * y

/-- An exact valuation witness without logarithms or extended integers. -/
def Exact (p : Prime) (t : Nat) (x : Rat) : Prop :=
  ∃ u, UnitAt p u ∧ x = base p ^ t * u

variable {p : Prime} {x y : Rat} {k j : Nat}

theorem Prime.mul_nondiv (p : Prime) {a b : Int} (ha : ¬ p.val ∣ a) (hb : ¬ p.val ∣ b) :
    ¬ p.val ∣ a * b := fun h => (p.factor _ _ h).elim ha hb

theorem Prime.one_nondiv (p : Prime) : ¬ p.val ∣ 1 := by
  have h := p.gtOne
  rw [Int.dvd_iff_emod_eq_zero, Int.emod_eq_of_lt (by decide) h]
  decide

theorem Local.int (p : Prime) (a : Int) : Local p a :=
  ⟨a, 1, p.one_nondiv, by simp⟩

theorem Local.zero (p : Prime) : Local p 0 := by simpa using int p 0

theorem Local.mul (hx : Local p x) (hy : Local p y) : Local p (x*y) := by
  obtain ⟨a,b,hb,hx⟩ := hx
  obtain ⟨c,d,hd,hy⟩ := hy
  exact ⟨a*c,b*d,p.mul_nondiv hb hd, by simp only [Rat.intCast_mul]; grind⟩

theorem Local.add (hx : Local p x) (hy : Local p y) : Local p (x+y) := by
  obtain ⟨a,b,hb,hx⟩ := hx
  obtain ⟨c,d,hd,hy⟩ := hy
  exact ⟨a*d+b*c,b*d,p.mul_nondiv hb hd, by simp only [Rat.intCast_add,Rat.intCast_mul]; grind⟩

theorem Local.neg (hx : Local p x) : Local p (-x) := by
  have h := (Local.int p (-1)).mul hx
  rwa [show ((-1:Int):Rat)*x = -x by grind] at h

theorem Local.sub (hx : Local p x) (hy : Local p y) : Local p (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact hx.add hy.neg

theorem Local.pow (hx : Local p x) (k : Nat) : Local p (x^k) := by
  induction k with
  | zero => simpa using Local.int p 1
  | succ k ih => rw [Rat.pow_succ]; exact ih.mul hx

theorem UnitAt.localize (hx : UnitAt p x) : Local p x := by
  obtain ⟨a,b,_,hb,hx⟩ := hx
  exact ⟨a,b,hb,hx⟩

theorem UnitAt.ne_zero (hx : UnitAt p x) : x ≠ 0 := by
  obtain ⟨a,b,ha,_,hx⟩ := hx
  intro h
  have h0 : a = 0 := Rat.intCast_inj.mp (by rw [←hx, h]; simp)
  exact ha (h0 ▸ Int.dvd_zero p.val)

theorem UnitAt.inv (hx : UnitAt p x) : UnitAt p x⁻¹ := by
  have h := hx.ne_zero
  obtain ⟨a,b,ha,hb,hx⟩ := hx
  exact ⟨b,a,hb,ha, by grind⟩

theorem UnitAt.shift (hx : UnitAt p x) (hy : Local p y) :
    UnitAt p (x + base p*y) := by
  obtain ⟨a,b,ha,hb,hx⟩ := hx
  obtain ⟨c,d,hd,hy⟩ := hy
  refine ⟨a*d+p.val*(c*b), b*d, ?_, p.mul_nondiv hb hd, ?_⟩
  · intro h
    have hh := Int.dvd_sub h (Int.dvd_mul_right p.val (c*b))
    exact p.mul_nondiv ha hd (by simpa using hh)
  · simp only [base, Rat.intCast_add, Rat.intCast_mul]
    grind

theorem Deep.localize (hx : Deep p k x) : Local p x := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ((Local.int p p.val).pow k).mul ha

theorem Deep.zero (p : Prime) (k : Nat) : Deep p k 0 :=
  ⟨0, Local.zero p, by simp⟩

theorem Deep.add (hx : Deep p k x) (hy : Deep p k y) : Deep p k (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,ha.add hb,by grind⟩

theorem Deep.mul (hx : Deep p k x) (hy : Local p y) : Deep p k (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a*y,ha.mul hy,by grind⟩

theorem Deep.weaken (hx : Deep p k x) (h : j ≤ k) : Deep p j x := by
  obtain ⟨a,ha,rfl⟩ := hx
  refine ⟨base p ^ (k-j)*a, ((Local.int p p.val).pow _).mul ha, ?_⟩
  rw [←Rat.mul_assoc, ←show base p ^ (j+(k-j)) = base p ^ j * base p ^ (k-j) by grind,
      Nat.add_sub_of_le h]

theorem Exact.ne_zero (hx : Exact p k x) : x ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hnz := hu.ne_zero
  have hb := pow_ne p k
  grind

theorem Exact.perturb (hx : Exact p k x) (hy : Deep p (k+1) (y-x)) :
    Exact p k y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,h⟩ := hy
  refine ⟨_, hu.shift hv, ?_⟩
  rw [Rat.pow_succ] at h
  grind

/-- Dividing a scaled error by two factors of valuation t costs only 2t
places, even if a numerator has much higher valuation. -/
theorem quotient_accuracy {n d n' d' : Rat} {r t : Nat}
    (hn : Local p n) (hd : Exact p t d) (ht : t ≤ r)
    (en : Deep p (2*r+1) (n'-n)) (ed : Deep p (2*r+1) (d'-d)) :
    d' ≠ 0 ∧ Deep p 1 (n'/d' - n/d) := by
  have hd' := hd.perturb (ed.weaken (by omega))
  refine ⟨hd'.ne_zero, ?_⟩
  have hn' := hd.ne_zero
  have hn'' := hd'.ne_zero
  obtain ⟨u,hu,hdu⟩ := hd
  obtain ⟨v,hv,hdv⟩ := hd'
  have ld : Local p d := hdu ▸ ((Local.int p p.val).pow _).mul hu.localize
  have e : Deep p (2*r+1) (n'*d-n*d') := by
    rw [show n'*d-n*d'=(n'-n)*d + (d'-d)*(-n) by grind]
    exact (en.mul ld).add (ed.mul hn.neg)
  obtain ⟨a,ha,he⟩ := e.weaken (j := t+t+1) (by omega)
  refine ⟨a*u⁻¹*v⁻¹, (ha.mul hu.inv.localize).mul hv.inv.localize, ?_⟩
  have hu0 := hu.ne_zero
  have hv0 := hv.ne_zero
  have hpow : base p ^ (t+t+1) = base p ^ t * base p ^ t * base p := by rw [Rat.pow_succ, pow_sum]
  rw [hpow] at he
  have hf : (n'/d' - n/d) * (d*d') = n'*d - n*d' := by grind
  have hg : base p ^ 1 * (a*u⁻¹*v⁻¹) * (d*d') = n'*d - n*d' := by
    rw [he, hdu, hdv, Rat.pow_succ]
    grind
  grind only

def Integral (x : Rat) : Prop := ∃ z : Int, x = z

def Grid (b : Nat) (x : Rat) : Prop := Integral (base two ^ b * x)

theorem Local.cancel_prime (hx : Local p x) (hi : Integral (base p * x)) :
    Integral x := by
  obtain ⟨a,b,hb,hx⟩ := hx
  obtain ⟨c,hc⟩ := hi
  have heq : c*b = p.val*a := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, ←hc, ←hx]
    simp only [base]; grind
  have hdc : p.val ∣ c := (p.factor c b (by rw [heq]; exact Int.dvd_mul_right _ _)).resolve_right hb
  obtain ⟨z,rfl⟩ := hdc
  have h0 := base_ne p
  rw [Rat.intCast_mul] at hc
  change base p*x = base p*z at hc
  exact ⟨z, by grind⟩

theorem Local.cancel_power (hx : Local p x) (s : Nat) (hi : Integral (base p ^ s * x)) :
    Integral x := by
  induction s with
  | zero => simpa using hi
  | succ s ih =>
    apply ih
    refine (((Local.int p p.val).pow s).mul hx).cancel_prime ?_
    change Integral (base p * (base p ^ s * x))
    rwa [←Rat.mul_assoc, Rat.mul_comm (base p), ←Rat.pow_succ]

theorem quotient_local {n d : Rat} {r t : Nat} (hn : Local p n) (hd : Exact p t d)
    (ht : t ≤ r) : Local p (base p ^ r * (n/d)) := by
  obtain ⟨u, hu, rfl⟩ := hd
  have h0 := hu.ne_zero
  have hp := pow_ne p t
  have h : base p ^ r * (n / (base p ^ t * u)) = base p ^ (r-t) * (n * u⁻¹) := by
    conv => lhs; arg 1; rw [← Nat.add_sub_of_le ht, pow_sum]
    grind
  rw [h]
  exact ((Local.int p p.val).pow _).mul (hn.mul hu.inv.localize)

theorem effective_grid {n d : Rat} {b r t : Nat} (hn : Local two n)
    (hd : Exact two t d) (ht : t ≤ r) (hg : Grid b (n/d)) :
    Grid (min b r) (n/d) := by
  by_cases h : b ≤ r
  · rw [Nat.min_eq_left h]; exact hg
  · have hle : r ≤ b := by omega
    rw [Nat.min_eq_right hle]
    apply (quotient_local hn hd ht).cancel_power (b-r)
    rwa [←Rat.mul_assoc, ←pow_sum, Nat.sub_add_cancel hle]

/-! The low-degree approximation is a polynomial syntactic object with
a total degree function. A record tree gives one natural root exponent
after scaling and a list of signed integral residues with variable indices.
Masks are fixed at the input being tested. A masked-out tree can be omitted.
No bound on the number of record trees is needed for the degree argument. -/

inductive Poly where
  | const (c : Rat) | var (i : Nat)
  | add (u v : Poly) | mul (u v : Poly)

def Poly.degree : Poly → Nat
  | .const _ => 0
  | .var _ => 1
  | .add u v => max u.degree v.degree
  | .mul u v => u.degree + v.degree

def Poly.eval (z : Reg Rat) : Poly → Rat
  | .const c => c
  | .var i => z i
  | .add u v => u.eval z + v.eval z
  | .mul u v => u.eval z * v.eval z

structure Digit where
  residue : Int
  index : Nat

def units (p : Prime) (z : Reg Rat) : List Digit → Rat
  | [] => 1
  | d :: ds => ((d.residue : Rat) + base p * z d.index) * units p z ds

def trim (p : Prime) : List Digit → Nat → Poly
  | [], _ => .const 1
  | d :: ds, 0 => .mul (.const d.residue) (trim p ds 0)
  | d :: ds, k+1 =>
    .add (.mul (.const d.residue) (trim p ds (k+1)))
      (.mul (.mul (.const (base p)) (.var d.index)) (trim p ds k))

theorem trim_degree (p : Prime) (ds : List Digit) (k : Nat) :
    (trim p ds k).degree ≤ k := by
  induction ds generalizing k with
  | nil => simp [trim, Poly.degree]
  | cons d ds ih =>
    cases k with
    | zero => simpa [trim, Poly.degree] using ih 0
    | succ k =>
      have h := ih k
      have h' := ih (k+1)
      simp only [trim, Poly.degree]
      omega

variable {z : Reg Rat}

theorem units_local (hz : ∀ i, Local p (z i)) (ds : List Digit) :
    Local p (units p z ds) := by
  induction ds with
  | nil => simpa [units] using Local.int p 1
  | cons d ds ih =>
    exact ((Local.int p d.residue).add ((Local.int p p.val).mul (hz _))).mul ih

theorem Deep.scale_left (hx : Deep p k x) (j : Nat) : Deep p (j+k) (base p ^ j*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a,ha,by rw [pow_sum, Rat.mul_assoc]⟩

theorem Deep.transport (hx : Deep p k x) (h : y = x) : Deep p k y := h ▸ hx

theorem trim_error (hz : ∀ i, Local p (z i)) (ds : List Digit) (k : Nat) :
    Deep p (k+1) ((trim p ds k).eval z - units p z ds) := by
  induction ds generalizing k with
  | nil => apply (Deep.zero p (k+1)).transport; simp only [trim,Poly.eval,units]; grind
  | cons d ds ih =>
    cases k with
    | zero =>
      have h := (ih 0).mul (Local.int p d.residue)
      have h' : Deep p 1 (base p * (z d.index * (-(units p z ds)))) :=
        ⟨_,(hz d.index).mul (units_local hz ds).neg,by simp⟩
      simpa only [trim, Poly.eval, units,
        show ((d.residue:Rat) * (trim p ds 0).eval z -
          (d.residue + base p*z d.index)*units p z ds) =
          ((trim p ds 0).eval z - units p z ds) * d.residue +
            base p * (z d.index * (-units p z ds)) by grind] using h.add h'
    | succ k =>
      have h := (ih (k+1)).mul (Local.int p d.residue)
      have h' := ((ih k).mul (hz d.index)).scale_left 1
      rw [Nat.add_comm 1, show base p ^ 1 = base p by simp] at h'
      simp only [trim, Poly.eval, units]
      apply (h.add h').transport
      grind

structure Word where
  offset : Nat
  digits : List Digit

def Word.value (p : Prime) (z : Reg Rat) (w : Word) :=
  base p ^ w.offset * units p z w.digits

def Word.cut (p : Prime) (n : Nat) (w : Word) : Poly :=
  if w.offset ≤ n then
    .mul (.const (base p ^ w.offset)) (trim p w.digits (n-w.offset))
  else .const 0

theorem Word.cut_degree (p : Prime) (n : Nat) (w : Word) :
    (w.cut p n).degree ≤ n := by
  unfold cut
  split
  · simp only [Poly.degree]
    have h := trim_degree p w.digits (n-w.offset)
    omega
  · simp [Poly.degree]

theorem Word.cut_error (hz : ∀ i, Local p (z i)) (n : Nat) (w : Word) :
    Deep p (n+1) ((w.cut p n).eval z - w.value p z) := by
  unfold cut
  split
  next h =>
    have he := (trim_error hz w.digits (n-w.offset)).scale_left w.offset
    rw [←Nat.add_assoc, Nat.add_sub_of_le h] at he
    apply he.transport
    simp only [Poly.eval, value]; grind
  next h =>
    have he : Deep p w.offset (base p ^ w.offset * (-units p z w.digits)) :=
      ⟨_,(units_local hz _).neg,rfl⟩
    apply (he.weaken (j := n+1) (by omega)).transport
    simp only [Poly.eval, value]; grind

def expansion (p : Prime) (z : Reg Rat) : List Word → Rat
  | [] => 0
  | w :: ws => w.value p z + expansion p z ws

def approxPoly (p : Prime) (n : Nat) : List Word → Poly
  | [] => .const 0
  | w :: ws => .add (w.cut p n) (approxPoly p n ws)

theorem expansion_local (hz : ∀ i, Local p (z i)) (ws : List Word) :
    Local p (expansion p z ws) := by
  induction ws with
  | nil => exact Local.zero p
  | cons w ws ih =>
    exact (((Local.int p p.val).pow w.offset).mul (units_local hz w.digits)).add ih

theorem approx_degree (p : Prime) (n : Nat) (ws : List Word) :
    (approxPoly p n ws).degree ≤ n := by
  induction ws with
  | nil => simp [approxPoly,Poly.degree]
  | cons w ws ih =>
    have h := w.cut_degree p n
    simp only [approxPoly,Poly.degree]
    omega

theorem approx_error (hz : ∀ i, Local p (z i)) (n : Nat) (ws : List Word) :
    Deep p (n+1) ((approxPoly p n ws).eval z - expansion p z ws) := by
  induction ws with
  | nil =>
    apply (Deep.zero p (n+1)).transport
    simp only [approxPoly, Poly.eval, expansion]; grind
  | cons w ws ih =>
    apply ((w.cut_error hz n).add ih).transport
    simp only [approxPoly, Poly.eval, expansion]; grind

/-- The local approximation theorem of Section 11, stated for arbitrary
lists of normalized formal terms. The degree bound is independent of the
length of either list. -/
theorem approximate_quotient (P Q : List Word) {t r : Nat}
    (hz : ∀ i, Local p (z i))
    (hq : Exact p t (expansion p z Q)) (ht : t ≤ r) :
    (approxPoly p (2*r) P).degree ≤ 2*r ∧
    (approxPoly p (2*r) Q).degree ≤ 2*r ∧
    (approxPoly p (2*r) Q).eval z ≠ 0 ∧
    Deep p 1 ((approxPoly p (2*r) P).eval z / (approxPoly p (2*r) Q).eval z -
      expansion p z P / expansion p z Q) :=
  ⟨approx_degree .., approx_degree ..,
    quotient_accuracy (expansion_local hz P) hq ht
      (approx_error hz _ P) (approx_error hz _ Q)⟩


/-! Formal trees are kept before evaluation, so a factor that vanishes at
one Boolean input need not affect the minimum exponent. Index 0 is reserved
for zero, allowing a fixed digit to encode a minus sign. -/

structure Tree where
  exponent : Int
  digits : List Digit

def Tree.value (p : Prime) (z : Reg Rat) (a : Tree) : Rat :=
  base p ^ a.exponent * units p z a.digits

def Tree.neg (a : Tree) : Tree := ⟨a.exponent, ⟨-1, 0⟩ :: a.digits⟩

def Tree.mul (a b : Tree) : Tree :=
  ⟨a.exponent + b.exponent, a.digits ++ b.digits⟩

def total (p : Prime) (z : Reg Rat) : List Tree → Rat
  | [] => 0
  | a :: as => a.value p z + total p z as

def times : List Tree → List Tree → List Tree
  | [], _ => []
  | a :: as, bs => bs.map (a.mul ·) ++ times as bs

theorem units_append (p : Prime) (z : Reg Rat) (as bs : List Digit) :
    units p z (as ++ bs) = units p z as * units p z bs := by
  induction as with
  | nil => simp [units]
  | cons a as ih => simp only [List.cons_append, units, ih, Rat.mul_assoc]

theorem total_append (p : Prime) (z : Reg Rat) (as bs : List Tree) :
    total p z (as ++ bs) = total p z as + total p z bs := by
  induction as with
  | nil => simp [total]; grind
  | cons a as ih => simp only [List.cons_append, total, ih, Rat.add_assoc]

theorem total_neg (p : Prime) (h0 : z 0 = 0) (as : List Tree) :
    total p z (as.map Tree.neg) = -total p z as := by
  induction as with
  | nil => simp [total]; grind
  | cons a as ih =>
    simp [total, ih, Tree.value, Tree.neg, units, h0]
    <;> grind

theorem total_times (p : Prime) (z : Reg Rat) (as bs : List Tree) :
    total p z (times as bs) = total p z as * total p z bs := by
  have scale (a : Tree) (cs : List Tree) :
      total p z (cs.map (a.mul ·)) = a.value p z * total p z cs := by
    induction cs with
    | nil => simp [total]
    | cons c cs ih =>
      rw [List.map_cons, total, ih, total]
      simp only [Tree.value, Tree.mul, units_append,
        Rat.zpow_add (base_ne p)]
      grind
  induction as with
  | nil => simp [times,total]
  | cons a as ih =>
    rw [times, total_append, scale, ih, total]; grind

abbrev Formal := List Tree × List Tree

def interp (p : Prime) (z : Reg Rat) (a : Formal) : Pair :=
  (total p z a.1, total p z a.2)

def F.expand (a b : Formal) : F → List Tree
  | .ln => a.1
  | .ld => a.2
  | .rn => b.1
  | .rd => b.2
  | .add x y => expand a b x ++ expand a b y
  | .sub x y => expand a b x ++ (expand a b y).map Tree.neg
  | .mul x y => times (expand a b x) (expand a b y)

theorem F.expand_correct (p : Prime) (h0 : z 0 = 0) (a b : Formal) (f : F) :
    total p z (f.expand a b) = f.eval (interp p z a) (interp p z b) := by
  induction f <;> simp_all only [expand,eval,total_append,total_neg p h0,total_times,interp]
  <;> grind

def symbolic : List Step → Reg Formal → Reg Formal
  | [], a => a
  | s :: ss, a =>
    let f := s.op.clear
    symbolic ss (put a s.dst (f.1.expand (a s.left) (a s.right),
      f.2.expand (a s.left) (a s.right)))

theorem symbolic_correct (p : Prime) (h0 : z 0 = 0) (ss : List Step)
    (v : Reg Rat) (a : Reg Formal) (h : Legal ss v)
    (ha : ∀ i, Represents (interp p z (a i)) (v i)) :
    ∀ i, Represents (interp p z (symbolic ss a i)) (run ss v i) := by
  induction ss generalizing v a with
  | nil => exact ha
  | cons s ss ih =>
    obtain ⟨hs, hss⟩ := h
    apply ih _ _ hss
    intro i
    by_cases hi : i = s.dst
    · simp only [put, Step.apply, if_pos hi, interp, F.expand_correct p h0]
      exact s.op.lift_correct (ha _) (ha _) hs
    · simp only [put, Step.apply, if_neg hi]
      exact ha i


def commonMin (a : Formal) : Int :=
  (((a.1 ++ a.2).map Tree.exponent).min?).getD 0

theorem commonMin_le (a : Formal) (t : Tree) (ht : t ∈ a.1 ++ a.2) :
    commonMin a ≤ t.exponent := by
  have hm : t.exponent ∈ (a.1 ++ a.2).map Tree.exponent :=
    List.mem_map.mpr ⟨t,ht,rfl⟩
  unfold commonMin
  cases h : ((a.1 ++ a.2).map Tree.exponent).min? with
  | none => rw [List.min?_eq_none_iff.mp h] at hm; contradiction
  | some v => exact (List.min?_eq_some_iff.mp h).2 _ hm

def normalize (m : Int) (as : List Tree) : List Word :=
  as.map fun t => ⟨(t.exponent - m).toNat, t.digits⟩

theorem total_normalize (p : Prime) (z : Reg Rat) (m : Int) (as : List Tree)
    (hm : ∀ t ∈ as, m ≤ t.exponent) :
    total p z as = base p ^ m * expansion p z (normalize m as) := by
  induction as with
  | nil => simp [normalize, total, expansion]
  | cons t ts ih =>
    have ht := hm t (by simp)
    have he : t.exponent = m + (↑(t.exponent - m).toNat : Int) := by omega
    have he' : base p ^ t.exponent =
        base p ^ m * base p ^ (t.exponent - m).toNat := by
      conv => lhs; rw [he, Rat.zpow_add (base_ne p), Rat.zpow_natCast]
    rw [total, ih (fun u hu => hm u (List.mem_cons_of_mem _ hu))]
    simp only [Tree.value, he', normalize, List.map_cons, expansion, Word.value]
    grind

def normal (a : Formal) : List Word × List Word :=
  (normalize (commonMin a) a.1, normalize (commonMin a) a.2)

theorem normal_correct (a : Formal) (ha : Represents (interp p z a) x) :
    Represents (expansion p z (normal a).1, expansion p z (normal a).2) x := by
  have hn := total_normalize p z (commonMin a) a.1
    (fun t h => commonMin_le a t (List.mem_append_left _ h))
  have hd := total_normalize p z (commonMin a) a.2
    (fun t h => commonMin_le a t (List.mem_append_right _ h))
  simp only [Represents, interp, hn, hd, normal] at *
  grind


/-- A structural zero has no tree. A nonzero leaf, possibly masked out
at this particular input, contributes one formal tree. -/
abbrev Leaves := Reg (Option Tree)

def initLeaves (a : Leaves) : Reg Formal := fun i =>
  ((a i).toList, [⟨0, []⟩])

def output (ss : List Step) (a : Leaves) (i : Nat) :=
  normal (symbolic ss (initLeaves a) i)

structure Encoding (p : Prime) (z v : Reg Rat) (a : Leaves) : Prop where
  reserved : z 0 = 0
  integral : ∀ j, Local p (z j)
  inputs : ∀ j, total p z (a j).toList = v j

variable {v : Reg Rat} {ss : List Step} {a : Leaves} {i r : Nat}

theorem output_correct (h : Legal ss v) (ha : Encoding p z v a) (i : Nat) :
    Represents (expansion p z (output ss a i).1, expansion p z (output ss a i).2)
      (run ss v i) := by
  apply normal_correct
  apply symbolic_correct p ha.reserved ss v _ h _ i
  intro j
  simp [initLeaves, Represents, interp, total, Tree.value, units, ha.inputs]
  <;> grind

def Depth (p : Prime) (z : Reg Rat) (ss : List Step) (a : Leaves) (i r : Nat) :=
  ∃ t, t ≤ r ∧ Exact p t (expansion p z (output ss a i).2)

def approximate (p : Prime) (ss : List Step) (a : Leaves) (i r : Nat) : Poly × Poly :=
  (approxPoly p (2*r) (output ss a i).1, approxPoly p (2*r) (output ss a i).2)

def Accurate (p : Prime) (z : Reg Rat) (r : Nat) (f : Poly × Poly) (x : Rat) :=
  f.1.degree ≤ 2*r ∧ f.2.degree ≤ 2*r ∧ f.2.eval z ≠ 0 ∧
    Deep p 1 (f.1.eval z / f.2.eval z - x)

theorem circuit_quotient (h : Legal ss v) (ha : Encoding p z v a)
    (hd : Depth p z ss a i r) :
    Accurate p z r (approximate p ss a i r) (run ss v i) := by
  obtain ⟨t,ht,he⟩ := hd
  rw [←(output_correct h ha i).2]
  exact approximate_quotient _ _ ha.integral he ht

theorem circuit_grid {b : Nat} (h : Legal ss v) (ha : Encoding two z v a)
    (hd : Depth two z ss a i r) (hg : Grid b (run ss v i)) :
    Grid (min b r) (run ss v i) := by
  obtain ⟨t,ht,he⟩ := hd
  rw [←(output_correct h ha i).2] at hg ⊢
  exact effective_grid (expansion_local ha.integral _) he ht hg

/-- Two local polynomial quotients for the same circuit output.
The encodings and units may differ at the two primes. -/
theorem two_places {b : Nat} {u : Reg Rat} {c : Leaves} (h : Legal ss v)
    (ha : Encoding two z v a) (hc : Encoding p u v c)
    (hd : Depth two z ss a i r) (he : Depth p u ss c i r)
    (hg : Grid b (run ss v i)) :
    clearCost ss ≤ 4 * ss.length ∧ Grid (min b r) (run ss v i) ∧
    Accurate two z r (approximate two ss a i r) (run ss v i) ∧
    Accurate p u r (approximate p ss c i r) (run ss v i) :=
  ⟨clearCost_le ss, circuit_grid h ha hd hg,
    circuit_quotient h ha hd, circuit_quotient h hc he⟩

end TensorLimits.Division

