import Geometry.Characteristics
import Geometry.Profiles
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Joint observations in arbitrary characteristic (§6.1)

The structure constants, local vectors, and centre-dependent linear
functionals form a single, explicit degree-four integral polynomial map.
The formal-identity argument is valid in arbitrary commutative rings.
-/
namespace TensorLimits.Observations
open TensorLimits.Signatures TensorLimits.Weights TensorLimits.Mixed TensorLimits.Entropy
open scoped Classical
noncomputable section
variable {I A R : Type} [Fintype I] [CommRing R]

def weight (y : I → R) (e : I → ℕ) : R := ∏ i, (y i)^(e i)

def value (y : I → R) (P : Raw I) : R :=
  (P.map fun p => (p.2:R) * weight y p.1).sum

lemma value_cons (y : I → R) (p : Row I) (P : Raw I) :
    value y (p::P) = (p.2:R) * weight y p.1 + value y P := rfl

lemma value_append (y : I → R) (P Q : Raw I) :
    value y (P ++ Q) = value y P + value y Q := by simp [value]

lemma value_neg (y : I → R) (P : Raw I) : value y (neg P) = -value y P := by
  induction P with
  | nil => simp [value,neg]
  | cons p t ih =>
    change value y ((p.1,-p.2)::neg t) = _
    rw [value_cons,value_cons,ih]
    simp
    ring

lemma weight_add (y : I → R) (a b : I → ℕ) :
    weight y (fun i => a i + b i) = weight y a * weight y b := by
  simp [weight,pow_add,Finset.prod_mul_distrib]

lemma value_times (y : I → R) (p : Row I) (Q : Raw I) :
    value y (times p Q) = (p.2:R) * weight y p.1 * value y Q := by
  induction Q with
  | nil => simp [value,times]
  | cons q t ih =>
    change value y (((fun i => p.1 i + q.1 i),p.2*q.2)::times p t) = _
    rw [value_cons,value_cons,ih]
    simp only [weight_add,Int.cast_mul]
    ring

lemma value_mul (y : I → R) (P Q : Raw I) :
    value y (Mixed.mul P Q) = value y P * value y Q := by
  induction P with
  | nil => simp [value,Mixed.mul]
  | cons p t ih =>
    change value y (times p Q ++ Mixed.mul t Q) = _
    rw [value_append,value_times,ih,value_cons,add_mul]

lemma by_coeff (y : I → R) (P : Raw I) (E : Finset (I → ℕ))
    (hE : ∀ p ∈ P, p.1 ∈ E) :
    value y P = ∑ e ∈ E, (coeff P e:R) * weight y e := by
  induction P with
  | nil => simp [value,coeff]
  | cons p t ih =>
    have h := hE p (by simp)
    have ch (e : I → ℕ) : coeff (p::t) e = (if p.1=e then p.2 else 0) + coeff t e := by simp [coeff]
    rw [value_cons,ih (fun q hq => hE q (List.mem_cons_of_mem _ hq))]
    simp only [ch,Int.cast_add,add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp [h]

theorem value_zero (y : I → R) (P : Raw I) (h : ∀ e, coeff P e = 0) :
    value y P = 0 := by
  rw [by_coeff y P (P.map Prod.fst).toFinset
    (fun p hp => List.mem_toFinset.mpr (List.mem_map_of_mem hp))]
  simp [h]

/-- Specialization of all formal identities into any commutative ring. -/
lemma specialize (P : A → Raw I) (y : I → R) (b : A → ℤ)
    (hb : ∀ a, value y (P a) = (b a:R)) (t : Test A) :
    value y (t.expand P) = (t.eval b:R) := by
  induction t with
  | zero => simp [Test.eval,Test.expand,value]
  | unit => simp [Test.eval,Test.expand,value,one,weight]
  | var a => exact hb a
  | add a c ha hc => simp [Test.eval,Test.expand,value_append,ha,hc]
  | sub a c ha hc => simp [Test.eval,Test.expand,value_append,value_neg,ha,hc,sub_eq_add_neg]
  | mul a c ha hc => simp [Test.eval,Test.expand,value_mul,ha,hc]

theorem value_mem (P : A → Raw I) (y : I → R) (b : A → Bool) (p : ℕ) [CharP R p]
    (hp : 1 < p) (hb : ∀ a, value y (P a) = if b a then 1 else 0) :
    b ∈ locus P := by
  refine ⟨p,by omega,?_⟩
  intro t ht
  apply (CharP.intCast_eq_zero_iff R p _).mp
  rw [← specialize P y _ (fun a => by simpa using hb a)]
  exact value_zero y _ ht

def delta (i : I) : I → ℕ := fun j => if j = i then 1 else 0
def atom (i : I) : Raw I := [(delta i,1)]

omit [Fintype I] in
lemma total_sum (e : I → ℕ) (l : List I) : total e l = (l.map e).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [total,ih]

theorem atom_small (i : I) : Poly (allIndices I) 1 1 (atom i) := by
  refine ⟨Nat.le_refl _,?_⟩
  intro p hp
  simp [atom] at hp
  subst p
  rw [total_sum,allIndices,Finset.sum_map_toList]
  simp [delta]

lemma value_atom (y : I → R) (i : I) : value y (atom i) = y i := by
  simp only [value,atom,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Int.cast_one,one_mul,weight]
  rw [Finset.prod_eq_single i]
  · simp [delta]
  · intro j _ hj; simp [delta,hj]
  · simp

def combine {J : Type} (P : J → Raw I) (l : List J) : Raw I := l.flatMap P

lemma combine_small {J : Type} (P : J → Raw I) {d : ℕ}
    (h : ∀ j, Poly (allIndices I) d 1 (P j)) (l : List J) :
    Poly (allIndices I) d l.length (combine P l) := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,by simp [combine]⟩
  | cons j l ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (h j).add ih

lemma value_combine {J : Type} (P : J → Raw I) (y : I → R) (l : List J) :
    value y (combine P l) = (l.map (fun j => value y (P j))).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change value y (P j ++ combine P l) = _
    rw [value_append,ih]; rfl

variable {k N s : ℕ}

abbrev Triple (s : ℕ) := Fin s × Fin s × Fin s
abbrev LocalIndex (k N s : ℕ) := Fin k × Fin N × Fin s
abbrev Parameter (k N s : ℕ) := Triple s ⊕ Triple s ⊕ LocalIndex k N s ⊕ LocalIndex k N s
abbrev Output (k N s : ℕ) := Fin s × Fin s × Fin k × Fin N
abbrev Centres (k N s : ℕ) := Fin s → Fin k → Fin N

/-- One term in the structure-constant expansion of L(u · v).
The parameter groups represent the linear forms, the multiplication
table, and the two local vectors. -/
def summand (c : Centres k N s) (o : Output k N s) (j : Triple s) : Raw (Parameter k N s) :=
  let (a,b,i,x) := o
  let (p,q,r) := j
  Mixed.mul (Mixed.mul (atom (.inl (a,b,r))) (atom (.inr (.inl (p,q,r)))))
    (Mixed.mul (atom (.inr (.inr (.inl (i,x,p)))))
      (atom (.inr (.inr (.inr (i,c a i,q))))))

def observations (c : Centres k N s) (o : Output k N s) : Raw (Parameter k N s) :=
  combine (summand c o) (allIndices (Triple s))

theorem observation_small (c : Centres k N s) (o : Output k N s) :
    Poly (allIndices (Parameter k N s)) 4 (s^3) (observations c o) := by
  have h (j : Triple s) :
      Poly (allIndices (Parameter k N s)) 4 1 (summand c o j) :=
    ((atom_small _).product (atom_small _)).product ((atom_small _).product (atom_small _))
  have hn : (allIndices (Triple s)).length = s^3 := by
    simp [allIndices,Triple]
    ring
  rw [← hn]
  exact combine_small _ h _

/-- The union spans all moduli and all choices of the free parameters. -/
theorem observation_bound (c : Centres k N s) (hs : 1 ≤ s) :
    (locus (observations c)).ncard ≤
      (cost (s^2*k*N) (s^3) * 33^(2*s^3 + 2*k*N*s))^2 := by
  have hO : Fintype.card (Output k N s) = s^2*k*N := by
    simp [Output]; ring
  have hP : Fintype.card (Parameter k N s) = 2*s^3 + 2*k*N*s := by
    simp [Parameter,Triple,LocalIndex]; ring
  have h := locus_count (d := 4) (L := s^3) (by decide)
    (Nat.one_le_pow _ _ hs) (observation_small c)
  rw [hO,hP] at h
  exact h

/-- Joint coefficient assignment from the structure constants, linear
forms and two families of local parameters. -/
def parameters (L C : Triple s → R) (u v : LocalIndex k N s → R) :
    Parameter k N s → R := Sum.elim L (Sum.elim C (Sum.elim u v))

theorem contraction (c : Centres k N s) (L C : Triple s → R)
    (u v : LocalIndex k N s → R) (a b : Fin s) (i : Fin k) (x : Fin N) :
    value (parameters L C u v) (observations c (a,b,i,x)) =
      ∑ p, ∑ q, ∑ r, L (a,b,r) * C (p,q,r) * (u (i,x,p)*v (i,c a i,q)) := by
  rw [observations,value_combine,allIndices,Finset.sum_map_toList]
  simp only [Triple,Fintype.sum_prod_type,summand,value_mul,value_atom,parameters,
    Sum.elim_inl,Sum.elim_inr]

variable {E : Type} [CommRing E] [Algebra R E]

theorem read_basis (B : Module.Basis (Fin s) R E) (F : E →ₗ[R] R) (u : E) :
    ∑ r, F (B r) * B.repr u r = F u := by
  calc
    _ = F (∑ i, B.repr u i • B i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    _ = F u := by rw [B.sum_repr]

theorem read_product (B : Module.Basis (Fin s) R E) (F : E →ₗ[R] R) (u v : E) :
    (∑ p, ∑ q, ∑ r, F (B r) * B.repr (B p*B q) r * (B.repr u p * B.repr v q)) =
      F (u*v) := by
  simp_rw [← Finset.sum_mul,read_basis]
  have hval : F ((∑ p, B.repr u p • B p)*(∑ q, B.repr v q • B q)) = F (u*v) := by
    rw [B.sum_repr,B.sum_repr]
  rw [← hval,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

def assignment (B : Module.Basis (Fin s) R E) (F : Fin s → Fin s → E →ₗ[R] R)
    (u v : Fin k → Fin N → E) : Parameter k N s → R :=
  parameters (fun p => F p.1 p.2.1 (B p.2.2))
    (fun p => B.repr (B p.1 * B p.2.1) p.2.2)
    (fun p => B.repr (u p.1 p.2.1) p.2.2)
    (fun p => B.repr (v p.1 p.2.1) p.2.2)

theorem read_assignment (c : Centres k N s) (B : Module.Basis (Fin s) R E)
    (F : Fin s → Fin s → E →ₗ[R] R) (u v : Fin k → Fin N → E)
    (a b : Fin s) (i : Fin k) (x : Fin N) :
    value (assignment B F u v) (observations c (a,b,i,x)) = F a b (u i x * v i (c a i)) := by
  rw [assignment,contraction]
  exact read_product B (F a b) (u i x) (v i (c a i))

/-- Values at centres after one site changes. -/
def altered (c : Centres k N s) (u : Fin k → Fin N → E)
    (F : Fin s → E →ₗ[R] R) (o : Output k N s) : R :=
  let (a,b,i,x) := o
  F b (u i x * ∏ j ∈ Finset.univ.erase i, u j (c a j))

theorem unit_map (c : Centres k N s) (B : Module.Basis (Fin s) R E)
    (u : Fin k → Fin N → E) (F : Fin s → E →ₗ[R] R)
    (h : ∀ i x, IsUnit (u i x)) :
    ∃ y : Parameter k N s → R, ∀ o, value y (observations c o) = altered c u F o := by
  have hex (i) (x) : ∃ v : E, v * u i x = 1 := (h i x).exists_left_inv
  choose v hv using hex
  let G : Fin s → Fin s → E →ₗ[R] R := fun a b =>
    (F b).comp (Algebra.lmul R E (∏ j, u j (c a j)))
  refine ⟨assignment B G u v,?_⟩
  rintro ⟨a,b,i,x⟩
  rw [read_assignment]
  change F b ((∏ j, u j (c a j)) * (u i x * v i (c a i))) =
    F b (u i x * ∏ j ∈ Finset.univ.erase i, u j (c a j))
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc
    _ = (v i (c a i) * u i (c a i)) *
        (u i x * ∏ j ∈ Finset.univ.erase i, u j (c a j)) := by ring
    _ = _ := by rw [hv,one_mul]

theorem unit_mem (c : Centres k N s) (B : Module.Basis (Fin s) R E)
    (u : Fin k → Fin N → E) (F : Fin s → E →ₗ[R] R)
    (h : ∀ i x, IsUnit (u i x)) (p : ℕ) [CharP R p] (hp : 1 < p)
    (b : Output k N s → Bool) (hb : ∀ o, altered c u F o = if b o then 1 else 0) :
    b ∈ locus (observations c) := by
  obtain ⟨y,hy⟩ := unit_map c B u F h
  exact value_mem _ y b p hp (fun o => (hy o).trans (hb o))

/-! ## Removing the unit hypothesis by polynomial specialization -/

open Polynomial
variable {K D : Type} [Field K] [CommRing D] [Algebra K D]

lemma exceptional [Module.Finite K D] (u : D) :
    ∃ p : Polynomial K, p ≠ 0 ∧ ∀ z : K, p.eval z ≠ 0 → IsUnit (u + algebraMap K D z) := by
  obtain ⟨p,hp,he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (-u)
  refine ⟨p,hp,?_⟩
  intro z hz
  have h := Polynomial.sub_dvd_eval_sub (algebraMap K D z) (-u) (p.map (algebraMap K D))
  have he' : (p.map (algebraMap K D)).eval (-u) = 0 := by
    rw [Polynomial.eval_map]
    exact he
  rw [he',Polynomial.eval_map_apply,sub_zero,sub_neg_eq_add,add_comm] at h
  exact isUnit_of_dvd_unit h ((isUnit_iff_ne_zero.mpr hz).map _)

def regular (f : K → K) : Prop := ∃ p : Polynomial K, ∀ z, p.eval z = f z

lemma regular_const (u : K) : regular (fun _ => u) :=
  ⟨Polynomial.C u,fun _ => by simp⟩

lemma regular_add {f g : K → K} (hf : regular f) (hg : regular g) :
    regular (fun z => f z + g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun z => by simp [hp z,hq z]⟩

lemma regular_sub {f g : K → K} (hf : regular f) (hg : regular g) :
    regular (fun z => f z - g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun z => by simp [hp z,hq z]⟩

lemma regular_mul {f g : K → K} (hf : regular f) (hg : regular g) :
    regular (fun z => f z * g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun z => by simp [hp z,hq z]⟩

def perturbed (u : Fin k → Fin N → D) (z : K) (i : Fin k) (x : Fin N) :=
  u i x + algebraMap K D z

lemma regular_prod (u : Fin k → D) (F : D →ₗ[K] K) (S : Finset (Fin k)) :
    regular (fun z => F (∏ i ∈ S, (u i + algebraMap K D z))) := by
  induction S using Finset.induction_on generalizing F with
  | empty => simpa using regular_const (F 1)
  | @insert i S hi ih =>
    have hh := regular_add (ih (F.comp (Algebra.lmul K D (u i))))
      (regular_mul (f := fun z => z) ⟨Polynomial.X,fun z => by simp⟩ (ih F))
    have hx (z : K) (w : D) :
        F ((u i + algebraMap K D z) * w) = F (u i * w) + z * F w := by
      rw [add_mul,map_add,← Algebra.smul_def,map_smul,smul_eq_mul]
    simp only [Finset.prod_insert hi,hx]
    exact hh

lemma regular_altered (c : Centres k N s) (u : Fin k → Fin N → D)
    (F : Fin s → D →ₗ[K] K) (o : Output k N s) :
    regular (fun z => altered c (perturbed u z) F o) := by
  obtain ⟨a,b,i,x⟩ := o
  let g := fun j => u j (c a j)
  have hh := regular_add
    (regular_prod g ((F b).comp (Algebra.lmul K D (u i x))) (Finset.univ.erase i))
    (regular_mul (f := fun z => z) ⟨Polynomial.X,fun z => by simp⟩
      (regular_prod g (F b) (Finset.univ.erase i)))
  have hx (z : K) (w : D) :
      F b ((u i x + algebraMap K D z) * w) = F b (u i x * w) + z * F b w := by
    rw [add_mul,map_add,← Algebra.smul_def,map_smul,smul_eq_mul]
  simp only [altered,perturbed,hx]
  exact hh

def run (v : A → K) : Test A → K
  | .zero => 0
  | .unit => 1
  | .var a => v a
  | .add a b => run v a + run v b
  | .sub a b => run v a - run v b
  | .mul a b => run v a * run v b

lemma run_regular (v : K → A → K) (h : ∀ a, regular (fun z => v z a)) (t : Test A) :
    regular (fun z => run (v z) t) := by
  induction t with
  | zero => exact regular_const 0
  | unit => exact regular_const 1
  | var a => exact h a
  | add _ _ i j => exact regular_add i j
  | sub _ _ i j => exact regular_sub i j
  | mul _ _ i j => exact regular_mul i j

lemma run_value (P : A → Raw I) (y : I → K) (t : Test A) :
    run (fun a => value y (P a)) t = value y (t.expand P) := by
  induction t with
  | zero => rfl
  | unit => simp [run,Test.expand,value,one,weight]
  | var a => rfl
  | add _ _ i j => rw [run,Test.expand,value_append,i,j]
  | sub _ _ i j => rw [run,Test.expand,value_append,value_neg,i,j,sub_eq_add_neg]
  | mul _ _ i j => rw [run,Test.expand,value_mul,i,j]

lemma run_int (v : A → ℤ) (t : Test A) :
    run (fun a => (v a:K)) t = (t.eval v:K) := by
  induction t <;> simp_all [run,Test.eval]

/-- Over an infinite field, perturbing by a common scalar suffices even
when some of the entries are zero divisors. Only the sampled outputs
must be binary. -/
theorem altered_mem [Infinite K] (c : Centres k N s) (B : Module.Basis (Fin s) K D)
    (u : Fin k → Fin N → D) (F : Fin s → D →ₗ[K] K)
    (p : ℕ) [CharP K p] (hp : 1 < p) (b : Output k N s → Bool)
    (hb : ∀ o, altered c u F o = if b o then 1 else 0) :
    b ∈ locus (observations c) := by
  letI : Module.Finite K D := Module.Finite.of_basis B
  choose q hq hqu using fun i x => exceptional (K := K) (u i x)
  let Q : Polynomial K := ∏ i, ∏ x, q i x
  have hn : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    Finset.prod_ne_zero_iff.mpr (fun x _ => hq i x))
  refine ⟨p,by omega,?_⟩
  intro t ht
  let v : K → Output k N s → K := fun z => altered c (perturbed u z) F
  obtain ⟨g,hg⟩ := run_regular v (regular_altered c u F) t
  change ∀ z, g.eval z = run (v z) t at hg
  have hzero : g * Q = 0 := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_zero,Polynomial.eval_mul]
    by_cases hz : Q.eval z = 0
    · rw [hz,mul_zero]
    have hu (i : Fin k) (x : Fin N) : IsUnit (perturbed u z i x) := by
      apply hqu
      have hh : (∏ i, ∏ x, (q i x).eval z) ≠ 0 := by
        simpa [Q,Polynomial.eval_prod] using hz
      have hi := Finset.prod_ne_zero_iff.mp hh i (Finset.mem_univ i)
      exact Finset.prod_ne_zero_iff.mp hi x (Finset.mem_univ x)
    obtain ⟨y,hy⟩ := unit_map c B (perturbed u z) F hu
    have he : v z = (fun o => value y (observations c o)) := funext (fun o => (hy o).symm)
    rw [hg z,he,run_value,value_zero _ _ ht,zero_mul]
  have hgz := (mul_eq_zero.mp hzero).resolve_right hn
  let w := fun o => if b o then (1:ℤ) else 0
  have hbit : v 0 = (fun o => (w o:K)) := by
    have h0 : perturbed u (0:K) = u := by funext i x; simp [perturbed]
    unfold v
    rw [h0]
    funext o
    simp [w,hb o]
  have hh := hg 0
  rw [hgz,Polynomial.eval_zero,hbit,run_int] at hh
  exact (CharP.intCast_eq_zero_iff K p _).mp hh.symm


open scoped TensorProduct

/-- Extend scalars to an infinite field of the same characteristic. The
linear observations on the original algebra specialize without change. -/
theorem base_change (L : Type) [Field L] [Algebra K L] [Infinite L]
    (c : Centres k N s) (B : Module.Basis (Fin s) K D)
    (u : Fin k → Fin N → D) (F : Fin s → D →ₗ[K] K)
    (p : ℕ) [CharP K p] (hp : 1 < p) (b : Output k N s → Bool)
    (hb : ∀ o, altered c u F o = if b o then 1 else 0) :
    b ∈ locus (observations c) := by
  letI : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  let j : D →ₐ[K] L ⊗[K] D := Algebra.TensorProduct.includeRight
  let v : Fin k → Fin N → L ⊗[K] D := fun i a => j (u i a)
  let G : Fin s → (L ⊗[K] D) →ₗ[L] L := fun a =>
    (TensorProduct.AlgebraTensorModule.rid K L L).toLinearMap.comp ((F a).baseChange L)
  have hG (a : Fin s) (w : D) : G a (j w) = algebraMap K L (F a w) := by
    change (TensorProduct.AlgebraTensorModule.rid K L L)
      ((F a).baseChange L ((1:L) ⊗ₜ[K] w)) = _
    rw [LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.rid_tmul,
      Algebra.smul_def,mul_one]
  apply altered_mem c (B.baseChange L) v G p hp b
  rintro ⟨a,t,i,x⟩
  have h' := congrArg (algebraMap K L) (hb (a,t,i,x))
  simp only [altered,v,← map_prod,← map_mul,hG]
  simpa only [altered,apply_ite (algebraMap K L),map_one,map_zero] using h'

theorem arbitrary_field (c : Centres k N s) (B : Module.Basis (Fin s) K D)
    (u : Fin k → Fin N → D) (F : Fin s → D →ₗ[K] K)
    (p : ℕ) [CharP K p] (hp : 1 < p) (b : Output k N s → Bool)
    (hb : ∀ o, altered c u F o = if b o then 1 else 0) :
    b ∈ locus (observations c) := by
  let L := FractionRing (Polynomial K)
  letI : Infinite L := Infinite.of_injective (algebraMap (Polynomial K) L)
    (IsFractionRing.injective (Polynomial K) L)
  exact base_change L c B u F p hp b hb


private theorem plus_two (n : ℕ) : n+2 ≤ 2^(n+1) :=
  Nat.lt_two_pow_self (n := n+1)

theorem observation_bits (c : Centres k N s) (hs : 1 ≤ s) :
    (locus (observations c)).ncard ≤ 2^(42*(k*N*s + s^3)) := by
  let u := k*N*s
  have hm : s^2*k*N + 2 ≤ 2^(s+1 + (u+1)) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul (plus_two s) (plus_two u))
    rw [show s^2*k*N = s*u by dsimp [u]; ring]
    nlinarith
  have ht : 2+(s^3).log2 ≤ 2^(s^3+1) := by
    have hs' : s^3 ≠ 0 := by positivity
    have hn : (s^3).log2 < 2^(s^3).log2 := Nat.lt_two_pow_self
    have hh := Nat.log2_self_le hs'
    have := plus_two (s^3)
    omega
  have hc : cost (s^2*k*N) (s^3) ≤ 2^(1+(s+1+(u+1))*2+(s^3+1)) := by
    rw [cost,pow_add,pow_add (2:ℕ) 1,pow_one,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm 2)) ht
  have hb : 33^(2*s^3+2*k*N*s) ≤ 2^(6*(2*s^3+2*u)) := by
    rw [show 2*k*N*s = 2*u by dsimp [u]; ring,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply (observation_bound c hs).trans
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul hc hb) 2)
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hs3 : s ≤ s^3 := by simpa using Nat.pow_le_pow_right hs (by decide : 1 ≤ 3)
  change _ ≤ 42 * (u + s^3)
  omega

/-- Realizations can use different positive characteristics and different
finite-dimensional commutative algebras. The centres alone are fixed. -/
def realized (c : Centres k N s) : Set (Output k N s → Bool) :=
  { b | ∃ (K D : Type) (_ : Field K) (_ : CommRing D) (_ : Algebra K D)
      (_ : Module.Basis (Fin s) K D) (u : Fin k → Fin N → D) (F : Fin s → D →ₗ[K] K)
      (p : ℕ) (_ : CharP K p), 1 < p ∧
      ∀ o, altered c u F o = if b o then 1 else 0 }

theorem realized_bound (c : Centres k N s) (hs : 1 ≤ s) :
    (realized c).ncard ≤ 2^(42*(k*N*s + s^3)) := by
  apply le_trans _ (observation_bits c hs)
  refine Set.ncard_le_ncard ?_
  rintro b ⟨K,D,hK,hD,hAl,B,u,F,p,hp,hp',hb⟩
  exact arbitrary_field c B u F p hp' b hb


/-- Including the choices of all centres. Their N^(k·s) possible
settings contribute at most k·N·s extra binary digits. -/
theorem all_centres (k N s : ℕ) (hs : 1 ≤ s) :
    {b : Output k N s → Bool | ∃ c : Centres k N s, b ∈ realized c}.ncard ≤
      2^(43*(k*N*s+s^3)) := by
  have hu := TensorLimits.Products.union_bound (2^(42*(k*N*s+s^3)))
    (Finset.univ : Finset (Centres k N s)) realized (fun c _ => realized_bound c hs)
  have hc : Fintype.card (Centres k N s) ≤ 2^(k*N*s) := by
    have he : Fintype.card (Centres k N s) = (N^k)^s := by
      simp [Centres]
    rw [he,show k*N*s = N*k*s by rw [Nat.mul_comm k],pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
  simp only [Finset.mem_univ,true_and,Finset.card_univ] at hu
  apply hu.trans
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end TensorLimits.Observations

