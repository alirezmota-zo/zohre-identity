import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A Laurent monomial is represented by two natural exponent vectors and a
nonzero rational coefficient. Testing every integral grading detects
equality of the vectors. Clearing a common denominator in a polynomial
relation gives the independence criterion below.
-/
open MvPolynomial
noncomputable section
namespace Zohre.Laurent
abbrev I := Option ℕ
abbrev E := I →₀ ℕ
abbrev Gr := I → ℤ
abbrev K := algebraicClosure ℚ ℂ

def x : I → ℂ
  | none => Real.pi
  | some n => riemannZeta (2*n+3)

theorem xn (i : I) : x i ≠ 0 := by
  cases i with
  | none => change (Real.pi:ℂ) ≠ 0; exact_mod_cast Real.pi_ne_zero
  | some n =>
    exact riemannZeta_ne_zero_of_one_lt_re (s := 2*n+3) (by simp; linarith [(Nat.cast_nonneg (α := ℝ) n)])

def mon (a : E) := a.prod (fun i k => x i ^ k)
def deg (g : Gr) : E →+ ℤ where
  toFun a := a.sum (fun i k => (k:ℤ)*g i)
  map_zero' := by simp
  map_add' a b := Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)

@[simp] lemma mon_zero : mon 0 = 1 := by simp [mon]
@[simp] lemma mon_single (i : I) : mon (Finsupp.single i 1) = x i := by
  simp [mon]
@[simp] lemma deg_single (g : Gr) (i : I) : deg g (Finsupp.single i 1) = g i := by
  change (Finsupp.single i (1:ℕ)).sum (fun j k => (k:ℤ)*g j) = g i
  simp
lemma mon_ne (a : E) : mon a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (xn i)

lemma mon_add (a b : E) : mon (a+b) = mon a * mon b :=
  Finsupp.prod_add_index' (by simp) (by intros; exact pow_add _ _ _)

lemma mon_nsmul (m : ℕ) (a : E) : mon (m • a) = mon a ^ m := by
  induction m with
  | zero => simp
  | succ m h => rw [succ_nsmul, mon_add, h, pow_succ]

lemma mon_sum {τ : Type*} (t : Finset τ) (f : τ → E) :
    mon (∑ i ∈ t, f i) = ∏ i ∈ t, mon (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha h => rw [Finset.sum_insert ha,Finset.prod_insert ha,mon_add,h]

def Grade (z : ℂ) (w : Gr → ℤ) : Prop :=
  ∃ (a b : E) (q : ℚ), q ≠ 0 ∧ z * mon b = (q:ℂ) * mon a ∧ ∀ g, deg g a - deg g b = w g

variable {z z' : ℂ} {w w' : Gr → ℤ}

lemma Grade.ne (h : Grade z w) : z ≠ 0 := by
  obtain ⟨a,b,q,hq,e,_⟩ := h
  exact left_ne_zero_of_mul (e.symm ▸ (mul_ne_zero (show (q:ℂ) ≠ 0 by exact_mod_cast hq) (mon_ne a)) :
    z * mon b ≠ 0)

lemma Grade.change (h : Grade z w) (e : ∀ g, w g = w' g) : Grade z w' :=
  funext e ▸ h

lemma Grade.rat (r : ℚ) (hr : r ≠ 0) : Grade (r:ℂ) (fun _ => 0) :=
  ⟨0,0,r,hr,rfl,fun _ => sub_self _⟩

lemma Grade.gen (i : I) : Grade (x i) (fun g => g i) :=
  ⟨Finsupp.single i 1,0,1,one_ne_zero,by simp,fun _ => by simp⟩

lemma Grade.mul (h : Grade z w) (h' : Grade z' w') :
    Grade (z*z') (fun g => w g + w' g) := by
  obtain ⟨a,b,q,hq,e,u⟩ := h
  obtain ⟨c,d,r,hr,f,v⟩ := h'
  refine ⟨a+c,b+d,q*r,mul_ne_zero hq hr,?_,fun g => ?_⟩
  · rw [mon_add,mon_add,mul_mul_mul_comm z z',e,f,Rat.cast_mul]; ring
  · dsimp only; rw [map_add,map_add,← u,← v]; ring

lemma Grade.inv (h : Grade z w) : Grade z⁻¹ (fun g => -w g) := by
  have hz := h.ne
  obtain ⟨a,b,q,hq,e,u⟩ := h
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  refine ⟨b,a,q⁻¹,inv_ne_zero hq,?_,fun g => by dsimp only; rw [← u];ring⟩
  rw [Rat.cast_inv]
  field_simp
  linear_combination -e

lemma Grade.div (h : Grade z w) (h' : Grade z' w') :
    Grade (z/z') (fun g => w g - w' g) := by
  rw [div_eq_mul_inv]
  exact (h.mul h'.inv).change fun _ => (sub_eq_add_neg _ _).symm

lemma Grade.pow (h : Grade z w) (n : ℕ) : Grade (z^n) (fun g => (n:ℤ)*w g) := by
  induction n with
  | zero => simpa using Grade.rat 1 one_ne_zero
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).change fun _ => by push_cast;ring

lemma Grade.rational (h : Grade z w) (hz : ∀ g, w g = 0) : ∃ q : ℚ, z = (q:ℂ) := by
  obtain ⟨a,b,q,hq,e,u⟩ := h
  have hab : a=b := by
    ext i
    let t : Gr := fun j => if j=i then 1 else 0
    have hd (m : E) : deg t m = (m i:ℤ) := by
      change (∑ j ∈ m.support, (m j : ℤ)*t j) = _
      rw [Finset.sum_eq_single i]
      · simp [t]
      · intro j _ hji; simp [t,hji]
      · intro hi; simp [Finsupp.notMem_support_iff.mp hi]
    have h' := u t
    rw [hd,hd,hz] at h'
    omega
  subst b
  exact ⟨q,mul_right_cancel₀ (mon_ne a) e⟩

/-- For a finite list of monomials, the exponent map being injective
implies algebraic independence over the full field of algebraic numbers. -/
theorem lift_independence {τ : Type*} [Fintype τ] (hx : AlgebraicIndependent K x)
    (y : τ → ℂ) (G : τ → Gr → ℤ) (hy : ∀ i, Grade (y i) (G i))
    (inj : ∀ d e : τ →₀ ℕ,
      (∀ g : Gr, ∑ i, (d i:ℤ)*G i g = ∑ i, (e i:ℤ)*G i g) → d=e) :
    AlgebraicIndependent K y := by
  classical
  choose a b q hq eq wt using hy
  apply algebraicIndependent_iff.mpr
  intro p hp
  let S := p.support
  let n (i : τ) := S.sup (fun d => d i)
  let D := ∑ i, n i • b i
  let A (d : τ →₀ ℕ) := ∑ i, (d i • a i + (n i - d i) • b i)
  let B (d : τ →₀ ℕ) : K := p.coeff d * ∏ i, (q i : K)^d i
  have hn (d : τ →₀ ℕ) (hd : d ∈ S) (i : τ) : d i ≤ n i :=
    Finset.le_sup (f := fun x => x i) hd
  have eval (d : τ →₀ ℕ) (hd : d ∈ S) :
      aeval x (monomial (A d) (B d)) =
        aeval y (monomial d (p.coeff d)) * mon D := by
    rw [aeval_monomial,aeval_monomial,Finsupp.prod_fintype d _ (by simp)]
    change algebraMap K ℂ (B d) * mon (A d) = _
    unfold B A D
    rw [map_mul,map_prod,mon_sum,mon_sum,mul_assoc,mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow,map_ratCast,mon_add,mon_nsmul,mon_nsmul,mon_nsmul,← mul_assoc,
        ← mul_pow,← eq,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le (hn d hd i)]
  have gr (d : τ →₀ ℕ) (hd : d ∈ S) (g : Gr) :
      deg g (A d) - deg g D = ∑ i, (d i:ℤ)*G i g := by
    unfold A D
    rw [map_sum,map_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add,map_nsmul,map_nsmul,map_nsmul,← wt i g]
    simp only [nsmul_eq_mul, Nat.cast_sub (hn d hd i)]
    ring
  have ha : Set.InjOn A S := by
    intro d hd e he heq
    exact inj d e fun g => by rw [← gr d hd g,← gr e he g,heq]
  have hp' : ∑ d ∈ S, monomial (A d) (B d) = 0 := by
    apply hx.eq_zero_of_aeval_eq_zero
    rw [map_sum,Finset.sum_congr (s₂ := S) rfl eval,← Finset.sum_mul,← map_sum]
    change aeval y (∑ d ∈ p.support, monomial d (p.coeff d)) * mon D = 0
    rw [← p.as_sum,hp,zero_mul]
  by_contra hne
  obtain ⟨d,hd⟩ := (MvPolynomial.support_nonempty.mpr hne)
  have hh := congrArg (fun p : MvPolynomial I K => p.coeff (A d)) hp'
  rw [coeff_sum, Finset.sum_eq_single_of_mem d hd] at hh
  · rw [coeff_monomial,ite_eq_left rfl] at hh
    simp only [AddMonoidAlgebra.coeff_zero] at hh
    exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hd) (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero _ (show (q i : K) ≠ 0 by exact_mod_cast hq i)))) hh
  · intro e he hne'
    rw [coeff_monomial,ite_eq_right (fun hh' => hne' (ha he hd hh'))]

end Zohre.Laurent
