import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Basic

/-!
The arithmetic in Theorem 2 uses signed integers. The weight together
with the odd coordinates determines all exponents, since pi has weight
two. We classify every integral relation, including nonprimitive ones.
-/
namespace Zohre.Families

def square (x : ℤ) := (2*x-1)^2

structure Progression (a b c n : ℤ) : Prop where
  start : 0 ≤ a
  skip : a ≠ 1
  mid : 2 ≤ b
  ab : a < b
  bc : b < c
  index : 2 ≤ n
  eqn : square a + square c = 2 * square b

def symbol (s k : ℤ) := if s % 2 = 1 ∧ s = k then (1 : ℤ) else 0

def pw (n : ℤ) := if n % 2 = 0 then (1 : ℤ) else 3
def po (n k : ℤ) := symbol (n+1) k - symbol n k
def wo (a b c k : ℤ) := symbol a k + symbol c k - 2 * symbol b k

def Relation (a b c n u v : ℤ) : Prop :=
  u * pw n + v * (a+c-2*b) = 0 ∧
  ∀ k : ℤ, u * po n k + v * wo a b c k = 0

def First (a b c n : ℤ) : Prop :=
  ∃ r : ℤ, 1 ≤ r ∧ a = 2*r*(r-1) ∧ b = 2*r^2+1 ∧ c = 2*r*(r+1) ∧ n = 2*r^2

def Second (a b c n : ℤ) : Prop :=
  ∃ j : ℤ, 1 ≤ j ∧ a = 3*j^2-1 ∧ b = 3*j*(j+1)+2 ∧ c = 3*(j+1)^2-1 ∧
    (n=a ∨ n=c) ∧ n%2=1

variable {a b c n u v : ℤ}

theorem weight_neg (h : Progression a b c n) : a+c-2*b < 0 := by
  have he := h.eqn
  unfold square at he
  by_contra! hn
  have hg := mul_nonneg hn (show 0 ≤ a+c+2*b-2 by linarith [h.mid])
  nlinarith [sq_pos_of_pos (show 0 < c-a by linarith [h.ab,h.bc])]

theorem even_forces (h : Progression a b c n) (he : n%2=0)
    (r : Relation a b c n u v) (hu : 0 < u) (hv : 0 < v) :
    u=2*v ∧ First a b c n := by
  have hodd : (n+1)%2=1 := by omega
  have hq := r.2 (n+1)
  simp [po,wo,symbol,he,hodd] at hq
  have hb : b=n+1 := by
    by_contra hb
    simp [hb] at hq
    split_ifs at hq <;> nlinarith
  have ha : a ≠ n+1 := by linarith [h.ab]
  have hc : c ≠ n+1 := by linarith [h.bc]
  simp [ha,hc,hb,hodd] at hq
  have hu' : u=2*v := by linarith
  have hw := r.1
  rw [pw,ite_eq_left he,hu',hb] at hw
  have hs : a+c=2*n := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show v*(a+c-2*n)=0 by linarith)).resolve_left hv.ne'
  have hsq := h.eqn
  unfold square at hsq
  rw [hb, show c=2*n-a by linarith] at hsq
  have hd : (n-a)^2 = 2*n := by nlinarith
  have hpar : (n-a)%2=0 := by
    have hy := congrArg (fun x : ℤ => x%2) hd
    change (n-a)^2%2 = (2*n)%2 at hy
    rw [sq, Int.mul_emod, show (2*n)%2=0 by omega] at hy
    have ht : (n-a)%2=0 ∨ (n-a)%2=1 := by omega
    rcases ht with ht|ht
    · exact ht
    · rw [ht] at hy; norm_num at hy
  let t := (n-a)/2
  have ht : n-a=2*t := by unfold t; omega
  have hn : n=2*t^2 := by rw [ht] at hd; nlinarith
  exact ⟨hu',t,by have := h.ab; have := h.bc; omega,by nlinarith,by nlinarith,by nlinarith,hn⟩

theorem odd_forces (h : Progression a b c n) (ho : n%2=1)
    (r : Relation a b c n u v) (hu : 0 < u) (hv : 0 < v) :
    u=v ∧ Second a b c n := by
  have he : (n+1)%2=0 := by omega
  have hq := r.2 n
  simp [po,wo,symbol,he,ho] at hq
  have hend : n=a ∨ n=c := by
    by_contra! hne
    simp [Ne.symm hne.1,Ne.symm hne.2] at hq
    split_ifs at hq <;> nlinarith
  have hb : b ≠ n := by rcases hend with ha|hc <;> linarith [h.ab,h.bc]
  have ha : a ≠ c := by linarith [h.ab,h.bc]
  have hu' : u=v := by
    rcases hend with h1|h2
    · rw [h1] at hq ho hb
      simp [ho, hb, ha.symm] at hq
      linarith
    · rw [h2] at hq ho hb
      simp [ho, hb, ha] at hq
      linarith
  have hw := r.1
  rw [pw,ite_eq_right (by omega),hu'] at hw
  have hs : a+c=2*b-3 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show v*(a+c-(2*b-3))=0 by linarith)).resolve_left hv.ne'
  have hsq := h.eqn
  unfold square at hsq
  rw [show a=2*b-3-c by linarith] at hsq
  have hd : (c-a)^2=12*b-15 := by
    rw [show a=2*b-3-c by linarith]; nlinarith
  have ht : (c-a)%3=0 := by
    have hy := congrArg (fun x : ℤ => x%3) hd
    change (c-a)^2%3 = (12*b-15)%3 at hy
    rw [sq,Int.mul_emod] at hy
    have he' : (12*b-15)%3=0 := by omega
    rw [he'] at hy
    rcases (show (c-a)%3=0 ∨ (c-a)%3=1 ∨ (c-a)%3=2 by omega) with h0|h1|h2
    · exact h0
    · rw [h1] at hy; norm_num at hy
    · rw [h2] at hy; norm_num at hy
  let j := (c-a-3)/6
  have hj : c-a=3*(2*j+1) := by unfold j; omega
  have hj0 : 0 ≤ j := by linarith [h.ab,h.bc]
  rw [hj] at hd
  have ha' : a=3*j^2-1 := by nlinarith
  have hpos : 1 ≤ j := by
    by_contra! h0
    have : j=0 := by omega
    rw [this] at ha'
    linarith [h.start]
  exact ⟨hu',j,hpos,ha',by nlinarith,by nlinarith,hend,ho⟩

theorem positive_relation (h : Progression a b c n)
    (r : Relation a b c n u v) (hv : 0 < v) :
    (u=2*v ∧ First a b c n) ∨ (u=v ∧ Second a b c n) := by
  have hw := r.1
  have ht := mul_neg_of_pos_of_neg hv (weight_neg h)
  have hu : 0 < u := by unfold pw at hw; split at hw <;> linarith
  by_cases he : n%2=0
  · exact Or.inl (even_forces h he r hu hv)
  · exact Or.inr (odd_forces h (by omega) r hu hv)

theorem first_relation (h : First a b c n) : Relation a b c n 2 1 := by
  obtain ⟨r,_,rfl,rfl,rfl,rfl⟩ := h
  have hh (x : ℤ) : (2*r*x)%2=0 := by rw [mul_assoc];omega
  have he : (2*r^2)%2=0 := by omega
  constructor
  · rw [pw,ite_eq_left he]; ring
  · intro k
    simp only [po,wo,symbol,he,hh,show (0:ℤ)≠1 by decide,false_and,ite_false]
    ring

theorem second_relation (h : Second a b c n) : Relation a b c n 1 1 := by
  obtain ⟨j,_,ha,hb,hc,hend,ho⟩ := h
  have hs : a+c=2*b-3 := by rw [ha,hb,hc];ring
  have hbe : b%2=0 := by
    rw [hb,mul_assoc]
    have hm : (j*(j+1))%2=0 := by
      rw [Int.mul_emod]
      rcases (show j%2=0 ∨ j%2=1 by omega) with h0|h1
      · rw [h0]; norm_num
      · rw [show (j+1)%2=0 by omega]; norm_num
    omega
  constructor
  · rw [pw,ite_eq_right (by omega)]; linarith
  · intro k
    rcases hend with rfl|rfl
    · simp [po,wo,symbol,hbe,show c%2=0 by omega,show (n+1)%2=0 by omega]
    · simp [po,wo,symbol,hbe,show a%2=0 by omega,show (n+1)%2=0 by omega]

theorem classify (h : Progression a b c n) (e : ℤ) :
    Relation a b c n e 1 ↔
      (e=2 ∧ First a b c n) ∨ (e=1 ∧ Second a b c n) := by
  constructor
  · intro he
    simpa only [mul_one] using positive_relation h he (by decide)
  · rintro (⟨rfl, hf⟩|⟨rfl,hs⟩)
    · exact first_relation hf
    · exact second_relation hs

theorem independent (h : Progression a b c n) (f : ¬First a b c n) (g : ¬Second a b c n)
    (r : Relation a b c n u v) : u=0 ∧ v=0 := by
  have impossible {x y : ℤ} (hy : 0 < y) (r' : Relation a b c n x y) : False :=
    (positive_relation h r' hy).elim (fun e => f e.2) (fun e => g e.2)
  rcases lt_trichotomy v 0 with hv|hv|hv
  · exact (impossible (neg_pos.mpr hv) (x := -u)
      ⟨by simp only [neg_mul, ← neg_add, r.1, neg_zero],
        fun k => by simp only [neg_mul, ← neg_add, r.2 k, neg_zero]⟩).elim
  · have hw := r.1
    exact ⟨by rw [hv,zero_mul,add_zero] at hw; unfold pw at hw; split at hw <;> linarith,hv⟩
  · exact (impossible hv r).elim

theorem first_progression (r : ℤ) (hr : 1 ≤ r) :
    Progression (2*r*(r-1)) (2*r^2+1) (2*r*(r+1)) (2*r^2) := by
  constructor
  · nlinarith
  · rw [mul_assoc]; omega
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · unfold square; ring

theorem second_progression (j : ℤ) (hj : 1 ≤ j) (e : ℤ)
    (he : e=3*j^2-1 ∨ e=3*(j+1)^2-1) :
    Progression (3*j^2-1) (3*j*(j+1)+2) (3*(j+1)^2-1) e := by
  constructor
  · nlinarith
  · have : 2 ≤ 3*j^2-1 := by nlinarith
    omega
  · nlinarith
  · nlinarith
  · nlinarith
  · rcases he with rfl|rfl <;> nlinarith
  · unfold square; ring

theorem second_endpoints (j : ℤ) : (3*j^2-1)%2 + (3*(j+1)^2-1)%2 = 1 := by
  have h : 3*(j+1)^2-1 = 3*j^2-1+6*j+3 := by ring
  rw [h]
  omega
end Zohre.Families
