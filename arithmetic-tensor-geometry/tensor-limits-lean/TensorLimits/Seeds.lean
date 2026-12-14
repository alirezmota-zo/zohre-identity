import Std

/-!
The integer seed construction of §§9–11 of *Integral lifts and the cost of
modular computation*.  The modulus need not be prime or a power of two.
The bit at the head is observed first.  Integer division in `step` is used
only for execution.  The recurrence in `read_word` certifies exact division
at every observed step, including the step after the last observation.
-/

namespace TensorLimits.Seeds

def bit (b : Bool) : Int := if b then 1 else 0

def slope (b : Bool) : Int := if b then 1 else -1

def step (w t : Int) : Int := (t * (t-1)) / w

def trace (w t : Int) : Nat → Int
  | 0 => t
  | i+1 => trace w (step w t) i

/-- The quadratic in the remaining digits when the first residue is fixed. -/
def quad (w : Int) (b : Bool) (x : Int) : Int := w*x*x + slope b*x

theorem exact_step (w : Int) (b : Bool) (x : Int) :
    (bit b + w*x) * (bit b + w*x - 1) = w * quad w b x := by
  cases b <;> simp [bit, slope, quad] <;> grind

theorem step_eq {w : Int} (hw : 2 ≤ w) (b : Bool) (x : Int) :
    step w (bit b + w*x) = quad w b x := by
  unfold step
  rw [exact_step, Int.mul_ediv_cancel_left _ (by omega : w ≠ 0)]

/-- A bounded iteration in the w-adic digits. It uses no search. -/
def invert (w : Int) (b : Bool) (u : Int) : Nat → Int
  | 0 => 0
  | n+1 =>
    let x := invert w b u n
    (x + slope b * (u - quad w b x)) % (w^(n+1))

theorem invert_spec (w : Int) (b : Bool) (u : Int) (n : Nat) :
    ∃ z : Int, quad w b (invert w b u n) = u + w^n*z := by
  induction n with
  | zero => exact ⟨-u, by simp [invert,quad]; omega⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    let x := invert w b u n
    let y := x + slope b * (u - quad w b x)
    let k := y / w^(n+1)
    let v := y % w^(n+1)
    have hv : v = y - w^(n+1)*k := by
      have hh := Int.emod_add_mul_ediv y (w^(n+1))
      change v + w^(n+1)*k = y at hh
      omega
    have hy : y = x - slope b * (w^n*z) := by
      change quad w b x = u + w^n*z at hz
      dsimp [y]
      rw [hz]
      grind
    have he : quad w b y = u + w^(n+1)*(-slope b*z*(x+y)) := by
      change quad w b x = u + w^n*z at hz
      rw [Int.pow_succ]
      cases b <;> simp only [quad, slope, Bool.false_eq_true, ↓reduceIte] at * <;> grind
    refine ⟨-slope b*z*(x+y) - k*(w*(v+y) + slope b), ?_⟩
    change quad w b v = _
    unfold quad at he ⊢
    grind

/-- The inverse is unique modulo the same power, even for composite w. -/
theorem inverse_unique (w : Int) (b : Bool) (x y : Int) (n : Nat)
    (h : ∃ z : Int, quad w b x = quad w b y + w^n*z) :
    ∃ k : Int, x = y + w^n*k := by
  induction n with
  | zero => exact ⟨x-y, by simp; omega⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := h
    rw [Int.pow_succ] at hz
    obtain ⟨k,hk⟩ := ih ⟨w*z, by rw [hz, Int.mul_assoc]⟩
    refine ⟨slope b*(z-k*(x+y)), ?_⟩
    rw [Int.pow_succ]
    cases b <;> simp only [quad,slope,Bool.false_eq_true,↓reduceIte] at * <;> grind

/-- Residue specification, independent of the actual decoder. -/
def Reads (w t : Int) : List Bool → Prop
  | [] => True
  | b :: bs => (∃ x : Int, t = bit b + w*x) ∧ Reads w (step w t) bs

theorem stable {w : Int} (hw : 2 ≤ w) {t : Int} {bs : List Bool}
    (ht : Reads w t bs) (z : Int) : Reads w (t + w^bs.length*z) bs := by
  induction bs generalizing t z with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨⟨x,rfl⟩,h⟩ := ht
    let y := x + w^bs.length*z
    have he : bit b + w*x + w^(b::bs).length*z = bit b + w*y := by
      rw [List.length_cons, Int.pow_succ]
      dsimp [y]
      grind
    rw [he]
    refine ⟨⟨y,rfl⟩, ?_⟩
    rw [step_eq hw] at h ⊢
    have hy : quad w b y = quad w b x + w^bs.length*(z*(w*(y+x)+slope b)) := by
      dsimp [y,quad]
      grind
    rw [hy]
    exact ih h _

/-- Each fibre is one residue class modulo w to the word length. -/
theorem reads_diff {w : Int} (hw : 2 ≤ w) {t u : Int} {bs : List Bool}
    (ht : Reads w t bs) (hu : Reads w u bs) :
    ∃ z : Int, t = u + w^bs.length*z := by
  induction bs generalizing t u with
  | nil => exact ⟨t-u,by simp; omega⟩
  | cons b bs ih =>
    obtain ⟨⟨x,rfl⟩,h⟩ := ht
    obtain ⟨⟨y,rfl⟩,g⟩ := hu
    rw [step_eq hw] at h g
    obtain ⟨z,hz⟩ := inverse_unique w b x y bs.length (ih h g)
    refine ⟨z,?_⟩
    rw [List.length_cons, Int.pow_succ, hz]
    grind

/-- Explicit canonical integer seed. -/
def seed (w : Int) : List Bool → Int
  | [] => 0
  | b::bs => (bit b + w * invert w b (seed w bs) bs.length) % w^(bs.length+1)

theorem seed_reads {w : Int} (hw : 2 ≤ w) (bs : List Bool) :
    Reads w (seed w bs) bs := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    let x := invert w b (seed w bs) bs.length
    let t := bit b + w*x
    have ht : Reads w t (b::bs) := by
      refine ⟨⟨x,rfl⟩, ?_⟩
      dsimp [t]
      rw [step_eq hw, show quad w b x = _ from (invert_spec w b (seed w bs) bs.length).choose_spec]
      exact stable hw ih _
    let m := w^(bs.length+1)
    have h : t % m = t + m * (-(t/m)) := by
      rw [Int.mul_neg]
      have he := Int.emod_add_mul_ediv t m
      omega
    change Reads w (t%m) (b::bs)
    rw [h]
    exact stable hw ht _

theorem seed_range {w : Int} (hw : 2 ≤ w) (bs : List Bool) :
    0 ≤ seed w bs ∧ seed w bs < w^bs.length := by
  cases bs with
  | nil => simp [seed]
  | cons b bs =>
    have hp : 0 < w^(bs.length+1) := Int.pow_pos (by omega)
    simp only [seed,List.length_cons]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩

theorem reads_iff {w : Int} (hw : 2 ≤ w) (t : Int) (bs : List Bool) :
    Reads w t bs ↔ t % w^bs.length = seed w bs := by
  constructor
  · intro ht
    obtain ⟨z,hz⟩ := reads_diff hw ht (seed_reads hw bs)
    rw [hz, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (seed_range hw bs).1 (seed_range hw bs).2
  · intro h
    have ht := stable hw (seed_reads hw bs) (t / w^bs.length)
    rwa [← h, Int.emod_add_mul_ediv] at ht

theorem read_word {w : Int} (hw : 2 ≤ w) {t : Int} {bs : List Bool}
    (h : Reads w t bs) (i : Nat) (hi : i < bs.length) :
    trace w t i % w = bit bs[i] ∧
    trace w t i * (trace w t i - 1) = w * trace w t (i+1) := by
  induction bs generalizing t i with
  | nil => simp at hi
  | cons b bs ih =>
    obtain ⟨⟨x,rfl⟩,h⟩ := h
    cases i with
    | zero =>
      simp only [trace, List.getElem_cons_zero, Int.add_mul_emod_self_left, step_eq hw, exact_step]
      exact ⟨Int.emod_eq_of_lt (by cases b <;> decide) (by cases b <;> simp [bit] <;> omega),trivial⟩
    | succ i =>
      simp only [trace, List.getElem_cons_succ]
      exact ih h i (by simpa using hi)

theorem seed_decode {w : Int} (hw : 2 ≤ w) (bs : List Bool)
    (i : Nat) (hi : i < bs.length) :
    trace w (seed w bs) i % w = bit bs[i] ∧
    trace w (seed w bs) i * (trace w (seed w bs) i - 1) =
      w * trace w (seed w bs) (i+1) :=
  read_word hw (seed_reads hw bs) i hi


/-! A formal occurrence tree records both choices of the repeated input at a
square independently.  The denotation of a tree `p` is the fraction
`p.num t / w ^ p.den`.  No simplification of fractions is needed. -/

inductive Tree : Nat → Type where
  | start : Tree 0
  | linear {n} : Tree n → Tree (n+1)
  | square {n} : Tree n → Tree n → Tree (n+1)

def Tree.num {n : Nat} (t : Int) : Tree n → Int
  | .start => t
  | .linear a => -(a.num t)
  | .square a b => a.num t * b.num t

def Tree.den {n : Nat} : Tree n → Nat
  | .start => 0
  | .linear a => a.den + 1
  | .square a b => (a.den + b.den) + 1

def height (n : Nat) : Nat := 2^n - 1

theorem height_succ (n : Nat) : height (n+1) = height n + height n + 1 := by
  unfold height
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos n
  omega

theorem Tree.den_bound {n : Nat} (p : Tree n) : p.den ≤ height n := by
  induction p with
  | start => decide
  | linear p ih => rw [den,height_succ]; omega
  | square p q ihp ihq => rw [den,height_succ]; omega

def full : (n : Nat) → Tree n
  | 0 => .start
  | n+1 => .square (full n) (full n)

theorem full_den (n : Nat) : (full n).den = height n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [full,Tree.den,ih,height_succ]

theorem den_divides {n : Nat} (w : Int) (p : Tree n) :
    w^p.den ∣ w^height n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le p.den_bound
  exact ⟨w^k,by rw [hk,Int.pow_add]⟩

/-- A local denominator certificate. When w = l^d * u with u a unit
at l, multiplying each formal fraction by l^(d*(2^n-1)) leaves a
fraction with denominator u^p.den, even before collecting terms.
The equality after clearing denominators works for arbitrary u. -/
theorem local_denominator {n : Nat} (t l u w : Int) (d : Nat)
    (hw : w = l^d * u) (p : Tree n) :
    ∃ a : Int, (l^(d * height n) * p.num t) * u^p.den = a * w^p.den := by
  refine ⟨(l^d)^(height n - p.den) * p.num t,?_⟩
  rw [hw, Int.pow_mul, Int.mul_pow]
  have h : (l^d)^height n = (l^d)^(height n - p.den) * (l^d)^p.den := by
    rw [← Int.pow_add,Nat.sub_add_cancel p.den_bound]
  rw [h]
  grind

/-- Sum over all trees with the right multiplicities. -/
def total : (n : Nat) → (Tree n → Int) → Int
  | 0, f => f .start
  | n+1, f =>
    total n (fun a => f (.linear a)) +
    total n (fun a => total n (fun b => f (.square a b)))

theorem total_mul (n : Nat) (f : Tree n → Int) (c : Int) :
    total n (fun p => c * f p) = c * total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total]
    have hs (a : Tree n) :
        total n (fun b => c * f (.square a b)) =
        c * total n (fun b => f (.square a b)) := ih (fun b => f (.square a b))
    simp only [hs,ih]
    grind

theorem total_mul_right (n : Nat) (f : Tree n → Int) (c : Int) :
    total n (fun p => f p * c) = total n f * c := by
  simpa only [Int.mul_comm c] using total_mul n f c

def scaled (w t : Int) {n : Nat} (p : Tree n) : Int :=
  p.num t * w^(height n - p.den)

theorem scaled_linear (w t : Int) {n : Nat} (p : Tree n) :
    scaled w t (.linear p) = (-w^height n) * scaled w t p := by
  unfold scaled
  rw [Tree.num, Tree.den, height_succ,
      show height n + height n + 1 - (p.den + 1) =
        height n + (height n - p.den) from by have := p.den_bound; omega,
      Int.pow_add]
  grind

theorem scaled_square (w t : Int) {n : Nat} (p q : Tree n) :
    scaled w t (.square p q) = scaled w t p * scaled w t q := by
  unfold scaled
  have := p.den_bound
  have := q.den_bound
  rw [Tree.num, Tree.den, height_succ,
      show height n + height n + 1 - (p.den + q.den + 1) =
        (height n - p.den) + (height n - q.den) from by omega,
      Int.pow_add]
  grind

theorem scaled_sum_succ (w t : Int) (n : Nat) :
    total (n+1) (scaled w t) =
      -w^height n * total n (scaled w t) + total n (scaled w t) * total n (scaled w t) := by
  rw [total]
  simp only [scaled_linear,scaled_square,total_mul,total_mul_right]

/-- The formal sum really evaluates to the integer trace on the certified
domain.  The equality includes the common denominator explicitly. -/
theorem scaled_sum {w : Int} (hw : 2 ≤ w) {t : Int} {bs : List Bool}
    (h : Reads w t bs) (i : Nat) (hi : i ≤ bs.length) :
    total i (scaled w t) = w^(height i) * trace w t i := by
  induction i with
  | zero => simp [total,scaled,Tree.num,Tree.den,height,trace]
  | succ i ih =>
    have he := (read_word hw h i hi).2
    rw [scaled_sum_succ,ih (by omega),height_succ, Int.pow_succ,Int.pow_add]
    grind

/-!
The masked construction in Corollary 9.6. Both sums have fixed masks.
The only variable parameters are the R integer seeds. The count of
vertices is R leaves, one row selector, C-1 shared quadratic steps and
one column selector. The grid condition holds off the addressed cells
as well, where the value is zero.
-/

/-- The sum of the first n data values multiplied by one-hot masks. -/
def masked (k : Nat) (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => masked k a n + (if k = n then 1 else 0) * a n

theorem masked_eq (k : Nat) (a : Nat → Int) (n : Nat) :
    masked k a n = if k < n then a k else 0 := by
  induction n with
  | zero => simp [masked]
  | succ n ih =>
    rw [masked,ih]
    split <;> split <;> split <;> grind

def parameters (w : Int) (C : Nat) (f : Nat → Bool) (i : Nat) : Int :=
  seed w (List.ofFn fun j : Fin C => f (i*C + j.val))

def inputSeed (R C : Nat) (a : Nat → Int) (x : Nat) : Int :=
  masked (x / C) a R

def output (w : Int) (R C : Nat) (a : Nat → Int) (x : Nat) : Int :=
  masked (x % C) (trace w (inputSeed R C a x)) C

theorem output_spec {w : Int} (hw : 2 ≤ w) (R C : Nat) (hc : 0 < C)
    (f : Nat → Bool) (x : Nat) (hx : x < R*C) :
    output w R C (parameters w C f) x % w = bit (f x) ∧
    ∀ j : Nat, j < C →
      let t := inputSeed R C (parameters w C f) x
      trace w t j * (trace w t j - 1) = w * trace w t (j+1) := by
  let bs := List.ofFn fun j : Fin C => f (x/C*C + j.val)
  have hl : bs.length = C := List.length_ofFn
  have hi : x/C < R := (Nat.div_lt_iff_lt_mul hc).mpr hx
  have hj : x%C < C := Nat.mod_lt _ hc
  have ht : inputSeed R C (parameters w C f) x = seed w bs := by
    rw [inputSeed, masked_eq, if_pos hi]
    rfl
  constructor
  · rw [output,masked_eq, if_pos hj,ht]
    have hd := (seed_decode hw bs (x%C) (by omega)).1
    rw [hd]
    dsimp [bs]
    rw [List.getElem_ofFn]
    dsimp
    rw [Nat.mul_comm (x/C) C,Nat.div_add_mod]
  · intro j hj'
    dsimp only
    rw [ht]
    exact (seed_decode hw bs j (by omega)).2

theorem zero_trace (w : Int) (n : Nat) : trace w 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [trace,step] using ih

theorem output_off (w : Int) (R C : Nat) (a : Nat → Int) (x : Nat)
    (hx : R*C ≤ x) : output w R C a x = 0 := by
  by_cases hc : 0 < C
  · have hi : ¬ (x/C < R) := fun h => Nat.not_lt_of_ge hx ((Nat.div_lt_iff_lt_mul hc).mp h)
    rw [output,masked_eq,if_pos (Nat.mod_lt _ hc),inputSeed,masked_eq,if_neg hi,zero_trace]
  · rw [output,masked_eq,if_neg (by omega)]

/-- The tree-wise bound is independent of masks and of all seed
numerators. In particular each leaf can use any row in the same tree. -/
theorem depth_bound {C j : Nat} (hj : j < C) (d : Nat) (p : Tree j) :
    d*p.den ≤ d*(2^(C-1)-1) := by
  apply Nat.mul_le_mul_left
  have hp := p.den_bound
  have hpow := Nat.pow_le_pow_right (by decide : 2 > 0) (show j ≤ C-1 by omega)
  unfold height at hp
  omega

theorem masked_table {w : Int} (hw : 2 ≤ w) (R C : Nat) (hc : 0 < C)
    (f : Nat → Bool) :
    ∃ a : Nat → Int, (∀ i, 0 ≤ a i ∧ a i < w^C) ∧
      (∀ x, x < R*C → output w R C a x % w = bit (f x)) ∧
      (∀ x, R*C ≤ x → output w R C a x = 0) ∧
      (∀ x j, j < C →
        let t := inputSeed R C a x
        trace w t j * (trace w t j - 1) = w * trace w t (j+1)) := by
  refine ⟨parameters w C f, ?_, fun x hx => (output_spec hw R C hc f x hx).1,
    fun x hx => output_off _ _ _ _ _ hx, ?_⟩
  · intro i
    simpa [parameters] using seed_range hw (List.ofFn fun j : Fin C => f (i*C+j.val))
  · intro x j hj
    by_cases hx : x < R*C
    · exact (output_spec hw R C hc f x hx).2 j hj
    · have hi : ¬ (x/C < R) := fun h => hx ((Nat.div_lt_iff_lt_mul hc).mp h)
      dsimp only
      rw [inputSeed,masked_eq,if_neg hi,zero_trace,zero_trace]
      simp

/-- A finite version of the masked parity lower bound. The cells are
the prefix of length min D (R*C) of any D-element domain.
The estimate uses the integer floor of log₂(2+r). -/
theorem parity_capacity_lower (D S r : Nat) (hs : 4 ≤ S) :
    ∃ R C : Nat, 0 < C ∧ R + 1 + (C-1) + 1 ≤ S ∧
      min D (S * min S (2+r).log2) ≤ 21 * min D (R*C) ∧
      (∀ j : Nat, j < C → ∀ p : Tree j, p.den ≤ r) ∧
      ∀ f : Nat → Bool, ∃ a : Nat → Int,
        (∀ i, 0 ≤ a i ∧ a i < (2:Int)^C) ∧
        (∀ x, x < min D (R*C) → output 2 R C a x % 2 = bit (f x)) ∧
        (∀ x, R*C ≤ x → output 2 R C a x = 0) ∧
        (∀ x j, j < C →
          let t := inputSeed R C a x
          trace 2 t j * (trace 2 t j - 1) = 2 * trace 2 t (j+1)) := by
  let R := S/2
  let C := min (S/4) (2+r).log2
  have hl : 1 ≤ (2+r).log2 := (Nat.le_log2 (by omega)).mpr (by simp)
  have hc : 0 < C := by dsimp [C]; omega
  have hs' : S ≤ 3 * R := by dsimp [R]; omega
  have hlog : min S (2+r).log2 ≤ 7*C := by dsimp [C]; omega
  have hsize := Nat.mul_le_mul hs' hlog
  have hre : (3*R)*(7*C) = 21*(R*C) := by grind
  rw [hre] at hsize
  refine ⟨R,C,hc,by dsimp [R,C]; omega,by omega,?_,?_⟩
  · intro j hj p
    have hj' : j+1 ≤ (2+r).log2 := by dsimp [C] at hj; omega
    have hp := (Nat.le_log2 (by omega : 2+r ≠ 0)).mp hj'
    rw [Nat.pow_succ] at hp
    have hp' := p.den_bound
    unfold height at hp'
    omega
  · intro f
    obtain ⟨a,ha,hb,hoff,he⟩ := masked_table (by decide : (2:Int) ≤ 2) R C hc f
    exact ⟨a,ha,fun x hx => hb x (by omega),hoff,he⟩


/-!
Ordinary binary gates. An address of n bits is represented by the natural
number k below 2^n. Its low bit is the supplied input k % 2. The remaining
bits are represented by k / 2. Neither extraction is a circuit operation.
The two selectors are separated by the common sequence of iterates.
-/

/-- Each internal selector reuses A and costs one subtraction, one
multiplication, and one addition. -/
def select : Nat → (Nat → Int) → Nat → Int
  | 0, a, _ => a 0
  | n+1, a, k =>
    let A := select n (fun i => a (2*i)) (k/2)
    let B := select n (fun i => a (2*i+1)) (k/2)
    A + (k%2 : Nat) * (B-A)

theorem select_eq (n : Nat) (a : Nat → Int) (k : Nat) (hk : k < 2^n) :
    select n a k = a k := by
  induction n generalizing k a with
  | zero =>
    simp only [Nat.pow_zero] at hk
    have h : k = 0 := by omega
    rw [h, select]
  | succ n ih =>
    rw [Nat.pow_succ] at hk
    have h' : k/2 < 2^n := by omega
    rw [select, ih _ _ h', ih _ _ h']
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h|h
    · have he : 2*(k/2) = k := by omega
      simp [h,he]
    · have he : 2*(k/2)+1 = k := by omega
      rw [he,h]
      simp
      omega

def selectorGates : Nat → Nat
  | 0 => 0
  | n+1 => selectorGates n + selectorGates n + 3

theorem selector_cost (n : Nat) : selectorGates n = 3*(2^n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectorGates, ih, Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega

def binaryInput (a b : Nat) (data : Nat → Int) (x : Nat) : Int :=
  select a data (x / 2^b)

def binaryOutput (w : Int) (a b : Nat) (data : Nat → Int) (x : Nat) : Int :=
  select b (trace w (binaryInput a b data x)) (x % 2^b)

/-- The shared computation uses one quadratic update per extra column.
Each update uses squaring, subtraction, and multiplication by 1/w. -/
def gateCount (a b : Nat) : Nat :=
  selectorGates a + 3*(2^b-1) + selectorGates b

theorem binary_table {w : Int} (hw : 2 ≤ w) (a b : Nat) (f : Nat → Bool) :
    gateCount a b ≤ 3*2^a + 6*2^b ∧
    ∃ data : Nat → Int, (∀ i, 0 ≤ data i ∧ data i < w^(2^b : Nat)) ∧
      (∀ x, x < 2^(a+b) →
        binaryOutput w a b data x % w = bit (f x) ∧
        (∀ j, j+1 < 2^b →
          let t := binaryInput a b data x
          trace w t j * (trace w t j - 1) = w * trace w t (j+1))) ∧
      ∀ j, j < 2^b → ∀ p : Tree j, p.den ≤ 2^(2^b-1 : Nat) - 1 := by
  constructor
  · rw [gateCount, selector_cost,selector_cost]
    omega
  obtain ⟨data,hdata,hbits,_,he⟩ := masked_table hw (2^a) (2^b) (Nat.two_pow_pos b) f
  refine ⟨data,hdata,?_,?_⟩
  · intro x hx
    rw [Nat.pow_add] at hx
    have hr := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr hx
    have hc := Nat.mod_lt x (Nat.two_pow_pos b)
    have hin : binaryInput a b data x = inputSeed (2^a) (2^b) data x := by
      rw [binaryInput,select_eq _ _ _ hr,inputSeed,masked_eq,if_pos hr]
    have hout : binaryOutput w a b data x = output w (2^a) (2^b) data x := by
      rw [binaryOutput,select_eq _ _ _ hc,hin,output,masked_eq,if_pos hc]
    rw [hout,hin]
    exact ⟨hbits x hx,fun j hj => he x j (by omega)⟩
  · intro j hj p
    simpa using depth_bound hj 1 p


/-!
The shared Boolean library for small depth.  Its fixed entries are computed
at design time.  We use the bijection between words and seeds for w = 2
only to number the 2^C possible rows.  No iteration is run by the circuit.
-/

def library (b : Nat) (i : Nat) (column : Nat) : Int :=
  select b (fun j => trace 2 i j % 2) column

def sharedOutput (a b : Nat) (wire : Nat → Nat) (x : Nat) : Int :=
  select a (fun i => library b (wire i) (x % 2^b)) (x / 2^b)

def sharedGates (a b : Nat) : Nat :=
  2^(2^b : Nat) * selectorGates b + selectorGates a

theorem shared_table (a b : Nat) (f : Nat → Bool) :
    ∃ wire : Nat → Nat, (∀ i, wire i < 2^(2^b : Nat)) ∧
      ∀ x, x < 2^(a+b) → sharedOutput a b wire x = bit (f x) := by
  let data := parameters 2 (2^b) f
  have hdata (i : Nat) : 0 ≤ data i ∧ data i < (2:Int)^(2^b : Nat) := by
    simpa [data,parameters] using seed_range (by decide : (2:Int) ≤ 2)
      (List.ofFn fun j : Fin (2^b) => f (i*2^b+j.val))
  refine ⟨fun i => (data i).toNat,?_,?_⟩
  · intro i
    have ht : ((2^(2^b : Nat) : Nat) : Int) = (2:Int)^(2^b : Nat) := by rw [Int.natCast_pow]; rfl
    have := hdata i
    dsimp only
    omega
  · intro x hx
    rw [Nat.pow_add] at hx
    have hr := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr hx
    have hc := Nat.mod_lt x (Nat.two_pow_pos b)
    have he := (output_spec (by decide : (2:Int) ≤ 2) (2^a) (2^b) (Nat.two_pow_pos b) f x hx).1
    rw [output,masked_eq,if_pos hc,inputSeed,masked_eq,if_pos hr] at he
    rw [sharedOutput,select_eq _ _ _ hr,library,select_eq _ _ _ hc,Int.toNat_of_nonneg (hdata _).1]
    exact he

theorem quadratic_le_exp (c : Nat) : c*c ≤ 4 * 2^c := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [Nat.pow_succ]
    by_cases hc : c < 3
    · rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with h | h | h <;> rw [h] <;> decide
    have := Nat.mul_le_mul_left c (show 3 ≤ c by omega)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

theorem cost_shared (a b : Nat) (h : 2^b + 2^b ≤ a+b) :
    sharedGates a b * 2^b ≤ 15 * 2^(a+b) := by
  have hh := Nat.mul_le_mul_left (2^(2^b : Nat)) (quadratic_le_exp (2^b))
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [Nat.pow_add 2 (2^b)] at he
  have hc := Nat.mul_le_mul_left (2^(2^b : Nat)) (show selectorGates b ≤ 3*2^b by
    rw [selector_cost]; omega)
  have hc' := Nat.mul_le_mul_right (2^b) hc
  have ha := Nat.mul_le_mul_right (2^b) (show selectorGates a ≤ 3*2^a by
    rw [selector_cost]; omega)
  rw [sharedGates,Nat.add_mul]
  rw [Nat.pow_add 2 a] at *
  grind

theorem cost_binary (a b : Nat) (h : b ≤ a) :
    gateCount a b * 2^b ≤ 9 * 2^(a+b) := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hc : gateCount a b ≤ 9 * 2^a := by
    rw [gateCount, selector_cost,selector_cost]
    omega
  rw [Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hc

/-- The common normalization T differs from min(sqrt D, n + log₂(2+r))
only by integer rounding, with D = 2^n. -/
def tradeoff (n r : Nat) := min (2^(n/2)) (n + (2+r).log2)

theorem small_depth_parameters (n r : Nat) (hn : 2 ≤ n) (hr : (2+r).log2 ≤ n) :
    ∃ a b : Nat, a+b = n ∧ sharedGates a b * tradeoff n r ≤ 120 * 2^n := by
  let b := (n/2).log2
  let a := n-b
  have hb : b ≤ n/2 := Nat.log2_le_self _
  have hab : a+b = n := by dsimp [a]; omega
  have hc : 2^b ≤ n/2 := Nat.log2_self_le (by omega)
  have hd : n/2 < 2^(b+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hd
  have ht : tradeoff n r ≤ 8*2^b := by unfold tradeoff; omega
  have hcost := cost_shared a b (by omega)
  rw [hab] at hcost
  refine ⟨a,b,hab,?_⟩
  have hmul := Nat.mul_le_mul_left (sharedGates a b) ht
  rw [Nat.mul_left_comm] at hmul
  omega

theorem large_depth_parameters (n r : Nat) (hn : 2 ≤ n) (hr : n ≤ (2+r).log2) :
    ∃ a b : Nat, a+b = n ∧ gateCount a b * tradeoff n r ≤ 36 * 2^n ∧
      (∀ j, j < 2^b → ∀ p : Tree j, p.den ≤ r) := by
  let H := min (2^(n/2)) (2+r).log2
  have hP := Nat.two_pow_pos (n/2)
  have hH : H ≠ 0 := by unfold H; omega
  let b := H.log2
  let a := n-b
  have hC : 2^b ≤ H := Nat.log2_self_le hH
  have hb : b ≤ n/2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans hC (Nat.min_le_left _ _))
  have hab : a+b = n := by dsimp [a]; omega
  have hd : H < 2^(b+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hd
  have ht : tradeoff n r ≤ 4*2^b := by unfold H at hd; unfold tradeoff; omega
  have hcost := cost_binary a b (by omega)
  rw [hab] at hcost
  refine ⟨a,b,hab,?_,?_⟩
  · have hmul := Nat.mul_le_mul_left (gateCount a b) ht
    rw [Nat.mul_left_comm] at hmul
    omega
  · intro j hj p
    have hj' : j + 1 ≤ (2+r).log2 := by unfold H at hC; omega
    have hp := (Nat.le_log2 (by omega : 2+r ≠ 0)).mp hj'
    rw [Nat.pow_succ] at hp
    have hp' := p.den_bound
    unfold height at hp'
    omega

/-- All-table upper bound of Theorem 9.5. Each disjunct gives a concrete
construction with its own gate count. In the first, all gates and constants
are integral. In the second, all shared iterations are exact, and the formal
tree bound is tested before collecting or cancelling terms. The address
split is uniform in the table. -/
theorem parity_gate_upper (n r : Nat) (hn : 2 ≤ n) :
    ∃ a b : Nat, a+b = n ∧
      ((sharedGates a b * tradeoff n r ≤ 120 * 2^n ∧
        ∀ f : Nat → Bool, ∃ wire : Nat → Nat, (∀ i, wire i < 2^(2^b : Nat)) ∧
          ∀ x, x < 2^n → sharedOutput a b wire x = bit (f x)) ∨
       (gateCount a b * tradeoff n r ≤ 36 * 2^n ∧
        (∀ j, j < 2^b → ∀ p : Tree j, p.den ≤ r) ∧
        ∀ f : Nat → Bool, ∃ data : Nat → Int, (∀ i, 0 ≤ data i ∧ data i < (2:Int)^(2^b : Nat)) ∧
         (∀ x, x < 2^n →
          binaryOutput 2 a b data x % 2 = bit (f x) ∧
          (∀ j, j+1 < 2^b →
           let t := binaryInput a b data x
           trace 2 t j * (trace 2 t j - 1) = 2 * trace 2 t (j+1))))) := by
  by_cases h : (2+r).log2 ≤ n
  · obtain ⟨a,b,hab,hcost⟩ := small_depth_parameters n r hn h
    refine ⟨a,b,hab,.inl ⟨hcost,?_⟩⟩
    rw [← hab]
    exact shared_table a b
  · obtain ⟨a,b,hab,hcost,hdepth⟩ := large_depth_parameters n r hn (by omega)
    refine ⟨a,b,hab,.inr ⟨hcost,hdepth,?_⟩⟩
    intro f
    obtain ⟨data,hdata,he,_⟩ := (binary_table (by decide : (2:Int) ≤ 2) a b f).2
    rw [hab] at he
    exact ⟨data,hdata,he⟩

end TensorLimits.Seeds
