import TensorLimits.LocalRatios
import TensorLimits.Depth

/-! Degree bounds for the rational functions implementing the local tests
in Lemma 7.2. The two polynomial components are formed independently of
the point of evaluation and may have a common factor. -/
namespace TensorLimits.RatioDegree

open TensorLimits.LocalRatios TensorLimits.Depth

variable {ι : Type}

structure Pair (ι : Type) where
  num : Poly ι
  den : Poly ι

def Pair.Bound (f : Pair ι) (d : Nat) : Prop :=
  f.num.wdeg (fun _ => 1) ≤ d ∧ f.den.wdeg (fun _ => 1) ≤ d

def Pair.At (f : Pair ι) (z : ι → Rat) (x : Rat) : Prop :=
  f.den.eval z ≠ 0 ∧ f.num.eval z = x*f.den.eval z

def Pair.common (p : Int) (f : Pair ι) : Poly ι :=
  .add (.mul f.den f.den) (.mul (.c p) (.mul f.num f.num))

def Pair.test (p : Int) (f : Pair ι) : Pair ι :=
  ⟨.mul f.den f.den,f.common p⟩

def Pair.compress (p : Int) (f : Pair ι) : Pair ι :=
  ⟨.mul f.num f.den,f.common p⟩

variable {p : Int} {d : Nat} {x : Rat} {f : Pair ι} {z : ι → Rat}

theorem test_bound (p : Int) (h : f.Bound d) :
    (f.test p).Bound (2*d) ∧ (f.compress p).Bound (2*d) := by
  simp only [Pair.Bound, Pair.test, Pair.compress, Pair.common, Poly.wdeg] at *
  omega

theorem pole_free (hp : Prime p) (x : Rat) : 1 + (p : Rat)*(x*x) ≠ 0 := by
  rcases integral_or_inverse hp x with hx | ⟨t,ht,he⟩
  · exact (hx.mul hp hx).unit.1
  · have h₁ : (1 + (p : Rat)*(x*x)) * ((p : Rat)*t*t) = 1 + (p : Rat)*(t*t) := by
      have h₂ : x*(p*t)*(x*(p*t)) = 1 := by rw [he,Rat.one_mul]
      grind
    intro h
    rw [h,Rat.zero_mul] at h₁
    exact (ht.mul hp ht).unit.1 h₁.symm

theorem mul_nonzero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro h
  exact ha (cancel hb (h.trans (Rat.zero_mul _).symm))

theorem test_at (hp : Prime p) (h : f.At z x) :
    (f.test p).At z (gate p x) ∧ (f.compress p).At z (code p x) := by
  have h₁ : (f.common p).eval z = (1 + p*(x*x)) * (f.den.eval z * f.den.eval z) := by
    simp only [Pair.common, Poly.eval, h.2]
    grind
  have hn : (f.common p).eval z ≠ 0 :=
    h₁.symm ▸ mul_nonzero (pole_free hp x) (mul_nonzero h.1 h.1)
  have h₂ : gate p x * (f.common p).eval z = f.den.eval z * f.den.eval z := by
    rw [h₁,← Rat.mul_assoc,gate,Rat.inv_mul_cancel _ (pole_free hp x),Rat.one_mul]
  refine ⟨⟨hn,h₂.symm⟩,hn,?_⟩
  simp only [Pair.compress,Poly.eval,code,h.2,Rat.mul_assoc,h₂]

def Pair.product (f : Pair ι) : List Nat → Pair ι
  | [] => ⟨.c 1,.c 1⟩
  | i :: is =>
      ⟨.mul (.add f.num (.mul (.c (-(i : Rat))) f.den)) (f.product is).num,
        .mul f.den (f.product is).den⟩

theorem product_bound (h : f.Bound d) (is : List Nat) :
    (f.product is).Bound (d * is.length) := by
  induction is with
  | nil => simp [Pair.product,Pair.Bound,Poly.wdeg]
  | cons i is ih =>
    simp only [Pair.product,Pair.Bound,Poly.wdeg,List.length_cons,Nat.mul_succ] at *
    omega

theorem product_at (h : f.At z x) (is : List Nat) :
    (f.product is).At z (roots x is) := by
  induction is with
  | nil => exact ⟨by change (1 : Rat) ≠ 0; decide,(Rat.one_mul _).symm⟩
  | cons i is ih =>
    refine ⟨mul_nonzero h.1 ih.1,?_⟩
    simp only [Pair.product,Poly.eval,roots,h.2,ih.2]
    grind


def Pair.next (p : Int) (f : Pair ι) : Pair ι :=
  let g := f.product (List.range p.toNat)
  ⟨g.num,.mul (.c p) g.den⟩

theorem next_bound (p : Int) (h : f.Bound d) : (f.next p).Bound (d*p.toNat) := by
  have h' := product_bound h (List.range p.toNat)
  simpa only [Pair.Bound, Pair.next, Poly.wdeg, List.length_range, Nat.zero_add] using h'

theorem next_at (hp : Prime p) (h : f.At z x) : (f.next p).At z (step p x) := by
  have h' := product_at h (List.range p.toNat)
  refine ⟨mul_nonzero hp.nonzero h'.1,?_⟩
  simp only [Pair.next,Poly.eval,step,h'.2,← Rat.mul_assoc,Rat.div_mul_cancel hp.nonzero]

def Pair.extract (p : Int) (f : Pair ι) : Nat → Pair ι
  | 0 => f
  | i+1 => (f.next p).extract p i

theorem extract_bound (p : Int) (h : f.Bound d) (i : Nat) :
    (f.extract p i).Bound (d * p.toNat^i) := by
  induction i generalizing d f with
  | zero => simpa only [Pair.extract,Nat.pow_zero,Nat.mul_one] using h
  | succ i ih =>
    rw [Pair.extract,Nat.pow_succ,Nat.mul_comm (p.toNat ^ i),← Nat.mul_assoc]
    exact ih (next_bound p h)

theorem extract_at (hp : Prime p) (h : f.At z x) (i : Nat) :
    (f.extract p i).At z (digit p x i) := by
  induction i generalizing f x with
  | zero => exact h
  | succ i ih => exact ih (next_at hp h)

/-- Each local test on a ratio of two minors of degree ≤ d is a quotient
of two polynomials of degree ≤ 2d p^i, evaluated wherever the ratio exists. -/
theorem ratio_tests (hp : Prime p) (h : f.Bound d) (ha : f.At z x) (i : Nat) :
    (f.test p).Bound (2*d) ∧ (f.test p).At z (gate p x) ∧
    ((f.compress p).extract p i).Bound (2*d*p.toNat^i) ∧
    ((f.compress p).extract p i).At z (digit p (code p x) i) :=
  ⟨(test_bound p h).1,(test_at hp ha).1,
    extract_bound p (test_bound p h).2 i,extract_at hp (test_at hp ha).2 i⟩

end TensorLimits.RatioDegree

