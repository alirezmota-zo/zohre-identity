import TensorLimits.Blocks

/-!
# Persistence under delayed inclusion

The finite geometric test from the companion paper is an explicit input,
`FiniteTest`. We prove its transfer to eventual coordinate subarrays, for
ordinary rational decompositions and for Gaussian-rational approximants.
The latter encode border rank using coordinatewise approximation at
arbitrary reciprocal integer precision. The Mathlib module Geometry.Border
identifies this encoding with Euclidean closure over ℂ.

The parameter t below is twice τ, so the squared error test scales by 2^t.
This permits the half-integral precision q + 3n/2 with integer arithmetic.
-/

namespace TensorLimits.Persistence
open TensorLimits.Blocks

abbrev Pos (n : Nat) := Fin n × Fin n × Fin n

structure Subarray (m n : Nat) where
  le : m ≤ n
  x : Fin m → Fin n
  y : Fin m → Fin n
  z : Fin m → Fin n
  xinj : Function.Injective x
  yinj : Function.Injective y
  zinj : Function.Injective z

variable {m n : Nat}

def Subarray.point (P : Subarray m n) (p : Pos m) : Pos n :=
  (P.x p.1, P.y p.2.1, P.z p.2.2)

theorem Subarray.inj (P : Subarray m n) : Function.Injective P.point := by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ h
  simp only [point, Prod.mk.injEq] at h
  rw [P.xinj h.1, P.yinj h.2.1, P.zinj h.2.2]

def restrict {α : Type} (P : Subarray m n) (A : Fin n → Fin n → Fin n → α) :
    Fin m → Fin m → Fin m → α := fun i j k => A (P.x i) (P.y j) (P.z k)

theorem cp_restrict (P : Subarray m n) {A : Cube n} {r : Nat} (h : HasCP A r) :
    HasCP (restrict P A) r := by
  induction h with
  | nil => exact HasCP.nil
  | cons x y z _ ih =>
    exact HasCP.cons (fun i => x (P.x i)) (fun j => y (P.y j)) (fun k => z (P.z k)) ih

abbrev G := Rat × Rat
abbrev GCube (n : Nat) := Fin n → Fin n → Fin n → G

def mul (a b : G) : G := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)
def add (a b : G) : G := (a.1+b.1, a.2+b.2)

inductive GaussianCP {n : Nat} : GCube n → Nat → Prop
  | zero : GaussianCP (fun _ _ _ => (0,0)) 0
  | cons {T : GCube n} {r : Nat} (x y z : Fin n → G) (h : GaussianCP T r) :
      GaussianCP (fun i j k => add (mul (mul (x i) (y j)) (z k)) (T i j k)) (r+1)

theorem gaussian_restrict (P : Subarray m n) {A : GCube n} {r : Nat} (h : GaussianCP A r) :
    GaussianCP (restrict P A) r := by
  induction h with
  | zero => exact GaussianCP.zero
  | cons x y z _ ih =>
    exact GaussianCP.cons (fun i => x (P.x i)) (fun j => y (P.y j)) (fun k => z (P.z k)) ih

def distSq (a : G) (b : Rat) := (a.1-b)*(a.1-b) + a.2*a.2

def Border (A : Cube n) (r : Nat) : Prop :=
  ∀ d : Nat, ∃ B : GCube n, GaussianCP B r ∧
    ∀ i j k, (d : Rat) * distSq (B i j k) (A i j k) ≤ 1

inductive Mode where
  | ordinary
  | border

def Size (mode : Mode) (A : Cube n) (r : Nat) : Prop :=
  match mode with
  | .ordinary => HasCP A r
  | .border => Border A r

theorem size_restrict (P : Subarray m n) {mode : Mode} {A : Cube n} {r : Nat}
    (h : Size mode A r) : Size mode (restrict P A) r := by
  cases mode with
  | ordinary => exact cp_restrict P h
  | border =>
    intro d
    obtain ⟨B, hb, hclose⟩ := h d
    exact ⟨restrict P B, gaussian_restrict P hb, fun i j k => hclose (P.x i) (P.y j) (P.z k)⟩

def sqSum (E : Cube n) : List (Pos n) → Rat
  | [] => 0
  | (i,j,k)::xs => E i j k * E i j k + sqSum E xs

/-- Squared Frobenius bound, tested on every list of distinct coordinates
of length at most the cube volume (including full enumerations). -/
def Frobenius (E : Cube n) (t : Nat) : Prop :=
  ∀ xs : List (Pos n), xs.Nodup → xs.length ≤ n^3 →
    ((2^t : Nat) : Rat) * sqSum E xs ≤ 1

theorem sqSum_restrict (P : Subarray m n) (E : Cube n) (xs : List (Pos m)) :
    sqSum (restrict P E) xs = sqSum E (xs.map P.point) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨i,j,k⟩
    simp only [sqSum, ih, List.map_cons, Subarray.point, restrict]

theorem frobenius_restrict (P : Subarray m n) {E : Cube n} {t : Nat}
    (h : Frobenius E t) : Frobenius (restrict P E) t := by
  intro xs hx hlen
  rw [sqSum_restrict]
  apply h
  · exact List.pairwise_map.mpr (List.Pairwise.imp (fun e ep => e (P.inj ep)) hx)
  · rw [List.length_map]
    exact Nat.le_trans hlen (Nat.pow_le_pow_left P.le _)

def Core (mode : Mode) (T Z E : Cube n) (w b M : Nat) : Prop :=
  0 < M ∧ Size mode Z M ∧
  (∀ i j k, ∃ a : Int, ((2^b : Nat) : Rat) * Z i j k = (a : Rat)) ∧
  (∀ i j k, ∃ g : Int, T i j k = Z i j k + (w : Rat) * (g : Rat) + E i j k)

def Reading (mode : Mode) (T : Cube n) (w t b M : Nat) : Prop :=
  ∃ Z E : Cube n, Core mode T Z E w b M ∧ Frobenius E t

theorem project (P : Subarray m n) {T : Cube n} {mode : Mode} {w t b M : Nat}
    (h : Reading mode T w t b M) : Reading mode (restrict P T) w t b M := by
  obtain ⟨Z,E,⟨hp,hr,hg,he⟩,hn⟩ := h
  refine ⟨restrict P Z, restrict P E, ⟨hp, size_restrict P hr, ?_, ?_⟩, frobenius_restrict P hn⟩
  · exact fun i j k => hg (P.x i) (P.y j) (P.z k)
  · exact fun i j k => he (P.x i) (P.y j) (P.z k)

/-- Squared-coordinate formulation of the pointwise coupled error. -/
def Coupled (mode : Mode) (T : Cube (2^n)) (q b M : Nat) : Prop :=
  ∃ Z E : Cube (2^n), Core mode T Z E (2^q) b M ∧
    ∀ i j k, ((2^(2*(q+3*n)) : Nat) : Rat) * (E i j k * E i j k) ≤ 1

theorem pointwise_sqSum {E : Cube n} {u : Nat}
    (h : ∀ i j k, ((2^u : Nat) : Rat) * (E i j k * E i j k) ≤ 1) (xs : List (Pos n)) :
    ((2^u : Nat) : Rat) * sqSum E xs ≤ (xs.length : Rat) := by
  induction xs with
  | nil => simp [sqSum, Rat.mul_zero, Rat.le_refl]
  | cons p xs ih =>
    rcases p with ⟨i,j,k⟩
    rw [sqSum, Rat.mul_add, List.length_cons, Nat.add_comm, Rat.natCast_add]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (h i j k)) (Rat.add_le_add_left.mpr ih)

theorem coupled_reading {T : Cube (2^n)} {mode : Mode} {q b M : Nat}
    (h : Coupled mode T q b M) : Reading mode T (2^q) (2*q+3*n) b M := by
  obtain ⟨Z,E,hcore,he⟩ := h
  refine ⟨Z,E,hcore,?_⟩
  intro xs _ hlen
  have hsum := Rat.le_trans (pointwise_sqSum he xs) (Rat.natCast_le_natCast.mpr hlen)
  have hpow : 2^(2*(q+3*n)) = (2^n)^3 * 2^(2*q+3*n) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, show 2*(q+3*n) = n*3+(2*q+3*n) by omega]
  rw [hpow, Rat.natCast_mul, Rat.mul_assoc] at hsum
  apply Rat.le_of_mul_le_mul_left (c:=(((2^n)^3 : Nat) : Rat)) _
    (Rat.natCast_pos.mpr (Nat.pow_pos (Nat.pow_pos (by decide))))
  rw [Rat.mul_one]
  exact hsum

def Eligible (B : Base) : Prop := Binary B.S ∧ B.S ≠ fun _ _ _ => 0

/-- A loss of at most D bits in the length of each leg. -/
def Includes (T : Cube (2^n)) (B : Base) (D : Nat) : Prop :=
  ∃ a : Nat, 2^n ≤ 2^D * B.d^a ∧
    ∃ P : Subarray (B.d^a) (2^n), restrict P T = B.power a

def Delayed (T : ∀ n : Nat, Cube (2^n)) : Prop :=
  ∀ B, Eligible B → ∃ D n₀, ∀ n ≥ n₀, Includes (T n) B D

theorem uniform_delay {T : ∀ n : Nat, Cube (2^n)} (h : Delayed T)
    (L : List Base) (ok : ∀ B ∈ L, Eligible B) :
    ∃ D n₀, ∀ n ≥ n₀, ∀ B ∈ L, Includes (T n) B D := by
  induction L with
  | nil => exact ⟨0,0, by simp⟩
  | cons B L ih =>
    obtain ⟨D₁,n₁,h₁⟩ := h B (ok B (by simp))
    obtain ⟨D₂,n₂,h₂⟩ := ih (fun S hs => ok S (by simp [hs]))
    refine ⟨D₁+D₂,n₁+n₂,?_⟩
    intro i hi S hs
    have widen {d : Nat} (hd : d ≤ D₁+D₂) (hu : Includes (T i) S d) :
        Includes (T i) S (D₁+D₂) := by
      obtain ⟨a,ha,hp⟩ := hu
      exact ⟨a,Nat.le_trans ha (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)),hp⟩
    rcases List.mem_cons.mp hs with rfl | hS
    · exact widen (by omega : D₁ ≤ D₁+D₂) (h₁ i (by omega))
    · exact widen (by omega : D₂ ≤ D₁+D₂) (h₂ i (by omega) S hS)

/-- The supply consumed by the finite geometric argument. The readings of
the various powers need not use any common local factors or shift. -/
def Supply (mode : Mode) (L : List Base) (D n w t b M : Nat) : Prop :=
  ∀ B ∈ L, ∃ a : Nat, B.d^a ≤ 2^n ∧ 2^n ≤ 2^D * B.d^a ∧
    Reading mode (B.power a) w t b M

theorem supply_of_reading {mode : Mode} {T : Cube (2^n)} {w t b M D : Nat}
    (h : Reading mode T w t b M) {L : List Base} (hin : ∀ B ∈ L, Includes T B D) :
    Supply mode L D n w t b M := by
  intro B hb
  obtain ⟨a,ha,P,he⟩ := hin B hb
  have hp := project P h
  rw [he] at hp
  exact ⟨a,P.le,ha,hp⟩

/-- u/v < 2/√3 for nonnegative rational exponents. -/
def Below (u v : Nat) := 0 < v ∧ 3*(u*u) < 4*(v*v)

/-- B ≥ (2^n)^(u/v), with t twice the accuracy exponent, so
B = M(1+2b/t). We only use this when t is positive. -/
def Budget (u v n t b M : Nat) := 2^(u*n) * t^v ≤ (M*(t+2*b))^v

/-- External finite comparison from [3, §2] and [5]. A test fixes its
finite list before any choice of bit loss D. The threshold may depend on
D. Parameter g specifies a reciprocal lower bound on t/n.
This is a hypothesis, not a theorem of this file. -/
def FiniteTest (mode : Mode) : Prop :=
  ∀ u v g, Below u v → 0 < g →
    ∃ L : List Base, (∀ B ∈ L, Eligible B) ∧
      ∀ D, ∃ n₀, ∀ n ≥ n₀, ∀ w t b M : Nat, 2 ≤ w → 2 ∣ w → 0 < t → n ≤ g*t →
        Supply mode L D n w t b M → Budget u v n t b M

/-- Lemma 2.1, transfer of the finite comparison to a family with no common
inclusion time and no common additive loss across the whole catalogue. -/
theorem persistence {mode : Mode} (test : FiniteTest mode) {T : ∀ n : Nat, Cube (2^n)}
    (h : Delayed T) {u v g : Nat} (hu : Below u v) (hg : 0 < g) :
    ∃ n₀, ∀ n ≥ n₀, ∀ w t b M : Nat, 2 ≤ w → 2 ∣ w → 0 < t → n ≤ g*t →
      Reading mode (T n) w t b M → Budget u v n t b M := by
  obtain ⟨L,ok,htest⟩ := test u v g hu hg
  obtain ⟨D,n₁,hd⟩ := uniform_delay h L ok
  obtain ⟨n₂,h₂⟩ := htest D
  refine ⟨n₁+n₂, ?_⟩
  intro i hi w t b M hw he hp hc hr
  exact h₂ i (by omega) w t b M hw he hp hc (supply_of_reading hr (hd i (by omega)))

/-- A rational exponent strictly between u/v and Γ. -/
theorem intermediate {u v : Nat} (h : Below u v) :
    ∃ r : Nat, 0 < r ∧ Below (u*r+1) (v*r) := by
  let r := 6*u+4
  have hr : 0 < r := by unfold r; omega
  refine ⟨r, hr, Nat.mul_pos h.1 hr, ?_⟩
  have hs : 6*u*r+3 < r*r := by
    calc
      _ < 6*u*r+4*r := by omega
      _ = (6*u+4)*r := by rw [Nat.add_mul]
      _ = r*r := rfl
  calc
    _ = 3*(u*u)*(r*r)+(6*u*r+3) := by grind
    _ < 3*(u*u)*(r*r)+r*r := Nat.add_lt_add_left hs _
    _ = (3*(u*u)+1)*(r*r) := by rw [Nat.succ_mul (3*(u*u))]
    _ ≤ 4*(v*v)*(r*r) := Nat.mul_le_mul_right _ h.2
    _ = 4*(v*r*(v*r)) := by ac_rfl

/-- Absorb the factor of two between the two grid penalties by spending
one reciprocal denominator in the exponent. -/
theorem absorb {u v r q b M : Nat} (hr : 0 < r) (hn : v*r ≤ n)
    (h : Budget (u*r+1) (v*r) n (2*q+3*n) b M) :
    2^(u*n)*(q+3*n)^v ≤ (M*(q+3*n+b))^v := by
  let H := q+3*n
  let t := 2*q+3*n
  let C := M*(H+b)
  apply (Nat.pow_le_pow_iff_left (n:=r) (by omega)).mp
  apply Nat.le_of_mul_le_mul_left (c:=2^(v*r)) _ (Nat.pow_pos (by decide))
  have hm : M*(t+2*b) ≤ 2*C := by
    rw [show 2*C = M*(2*(H+b)) by unfold C; ac_rfl]
    apply Nat.mul_le_mul_left
    unfold H t; omega
  calc
    2^(v*r) * (2^(u*n)*H^v)^r
        = (2^(v*r)*(2^(u*n))^r)*H^(v*r) := by
          rw [Nat.mul_pow, ← Nat.pow_mul H, Nat.mul_assoc]
    _ ≤ (2^n*(2^(u*n))^r)*t^(v*r) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn))
            (Nat.pow_le_pow_left (show H ≤ t by unfold H t; omega) _)
    _ = 2^((u*r+1)*n)*t^(v*r) := by
          rw [← Nat.pow_mul, ← Nat.pow_add, Nat.succ_mul, Nat.mul_right_comm u n, Nat.add_comm n]
    _ ≤ (M*(t+2*b))^(v*r) := h
    _ ≤ (2*C)^(v*r) := Nat.pow_le_pow_left hm _
    _ = 2^(v*r)*(C^v)^r := by rw [Nat.mul_pow, Nat.pow_mul C]

/-- Coupled form of Lemma 2.1, uniform over every q ≥ 1. -/
theorem coupled_persistence {mode : Mode} (test : FiniteTest mode)
    {T : ∀ n : Nat, Cube (2^n)} (h : Delayed T) {u v : Nat} (hu : Below u v) :
    ∃ n₀, ∀ n ≥ n₀, ∀ q b M : Nat, 0 < q → Coupled (T:=T n) mode q b M →
      2^(u*n)*(q+3*n)^v ≤ (M*(q+3*n+b))^v := by
  obtain ⟨r,hr,hmid⟩ := intermediate hu
  obtain ⟨n₁,h₁⟩ := persistence test h hmid (show 0 < 1 by decide)
  refine ⟨n₁ + v*r, ?_⟩
  intro i hi q b M hq hc
  have hw : 2 ≤ 2^q := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ q from hq)
  have he : 2 ∣ 2^q := by
    cases q with
    | zero => omega
    | succ q => exact ⟨2^q, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  exact absorb hr (by omega) (h₁ i (by omega) _ _ _ _ hw he (by omega) (by omega)
    (coupled_reading hc))

theorem cp_gaussian {T : Cube n} {r : Nat} (h : HasCP T r) :
    GaussianCP (fun i j k => (T i j k,0)) r := by
  induction h with
  | nil => exact GaussianCP.zero
  | cons x y z _ ih =>
    simpa only [add, mul, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.sub_eq_add_neg, show -(0:Rat) = 0 by decide]
      using GaussianCP.cons (fun i => (x i,0)) (fun i => (y i,0)) (fun i => (z i,0)) ih

theorem cp_size (mode : Mode) {T : Cube n} {r : Nat} (h : HasCP T r) :
    Size mode T r := by
  cases mode with
  | ordinary => exact h
  | border =>
    intro d
    refine ⟨_, cp_gaussian h, ?_⟩
    intro i j k
    simp only [distSq, Rat.sub_eq_add_neg, Rat.add_neg_cancel, Rat.add_zero, Rat.mul_zero]
    decide

theorem exact_coupled (mode : Mode) {T : Cube (2^n)} {q M : Nat} (h : ExactReading T q M) :
    Coupled mode T q 0 M := by
  obtain ⟨hp,Z,hcp,hi,he⟩ := h
  refine ⟨Z,fun _ _ _ => 0,⟨hp,cp_size mode hcp,?_,?_⟩,?_⟩
  · intro i j k
    obtain ⟨a,ha⟩ := hi i j k
    exact ⟨a, by simpa [Rat.one_mul] using ha.symm⟩
  · intro i j k
    obtain ⟨g,hg⟩ := he i j k
    exact ⟨g, by simpa [Rat.add_zero, Rat.natCast_pow] using hg⟩
  · intro i j k
    rw [Rat.mul_zero, Rat.mul_zero]
    decide

/-- The structural lower-bound condition on dyadic slots. Every eligible
cube has some fixed index i and eventually occurs to the largest exponent
a that fits in the slot of width 2^(n-i). -/
def FullSlots (T : ∀ n : Nat, Cube (2^n)) : Prop :=
  ∀ B, Eligible B → ∃ i n₀ : Nat, ∀ n ≥ n₀, ∃ a : Nat,
    2^i * B.d^a ≤ 2^n ∧ 2^n < 2^i * B.d^(a+1) ∧
    ∃ P : Subarray (B.d^a) (2^n), restrict P (T n) = B.power a

theorem delayed_of_full {T : ∀ n : Nat, Cube (2^n)} (h : FullSlots T) : Delayed T := by
  intro B hb
  obtain ⟨i,n₀,hi⟩ := h B hb
  refine ⟨i + B.d, n₀, ?_⟩
  intro j hj
  obtain ⟨a,_,ha,hp⟩ := hi j hj
  refine ⟨a, Nat.le_trans (Nat.le_of_lt ha) ?_, hp⟩
  rw [Nat.pow_succ, Nat.pow_add, Nat.mul_comm (B.d^a), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))

def unitBase : Base := ⟨2, by decide, fun _ _ _ => 1⟩

theorem unit_eligible : Eligible unitBase := by
  refine ⟨fun _ _ _ => Or.inr rfl, ?_⟩
  intro e
  have h := congrFun (congrFun (congrFun e ⟨0,by decide⟩) ⟨0,by decide⟩) ⟨0,by decide⟩
  exact (by decide : (1:Rat) ≠ 0) h

theorem unit_power (a : Nat) (i j k : Fin (unitBase.d^a)) :
    unitBase.power a i j k = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [Base.power, ih, Rat.one_mul]; rfl

theorem delayed_nonzero {T : ∀ n : Nat, Cube (2^n)} (h : Delayed T) :
    ∃ n₀, ∀ n ≥ n₀, T n ≠ fun _ _ _ => 0 := by
  obtain ⟨D,n₀,hu⟩ := h unitBase unit_eligible
  refine ⟨n₀,?_⟩
  intro i hi he
  obtain ⟨a,_,P,hp⟩ := hu i hi
  rw [he] at hp
  let j : Fin (unitBase.d ^ a) := ⟨0, Nat.pow_pos (by decide)⟩
  have h₀ := congrFun (congrFun (congrFun hp j) j) j
  rw [unit_power] at h₀
  exact (by decide : (0:Rat) ≠ 1) h₀

/-- Corollary 2.3 under the two external inputs and the dyadic family's
structural conditions. For every fixed u/v below Γ, eventually all
coupled readings have budget at least (2^n)^(u/v), while the ordinary
rank itself gives an exact coupled reading at every positive q and grows
subquadratically. -/
theorem dyadic_bounds {C : Catalogue} {mode : Mode}
    (base : FixedPowerBound C) (test : FiniteTest mode)
    (bs : ∀ n, List (Block C (2^n)))
    (ordered : ∀ n, (bs n).Pairwise fun x y => x.idx < y.idx)
    (start : ∀ n b, b ∈ bs n → 0 < b.idx)
    (slot : ∀ n b, b ∈ bs n → 2^b.idx * b.width ≤ 2^n)
    (binary : ∀ n, Binary (assemble (bs n)))
    (full : FullSlots (fun n => assemble (bs n))) :
    Subquadratic (fun n => 2^n) (fun n => rank (assemble (bs n))) ∧
      ∀ u v, Below u v → ∃ n₀, ∀ n ≥ n₀, ∀ q : Nat, 0 < q →
        Coupled mode (assemble (bs n)) q 0 (rank (assemble (bs n))) ∧
        ∀ b M, Coupled mode (assemble (bs n)) q b M →
          2^(u*n)*(q+3*n)^v ≤ (M*(q+3*n+b))^v := by
  refine ⟨dyadic_subquadratic base bs ordered start slot, ?_⟩
  intro u v hu
  have hd := delayed_of_full full
  obtain ⟨n₁,hnz⟩ := delayed_nonzero hd
  obtain ⟨n₂,hp⟩ := coupled_persistence test hd hu
  refine ⟨n₁+n₂,?_⟩
  intro i hi q hq
  exact ⟨exact_coupled mode (binary_exact_rank _ (binary i) (hnz i (by omega)) q),
    fun b M => hp i (by omega) q b M hq⟩

end TensorLimits.Persistence
