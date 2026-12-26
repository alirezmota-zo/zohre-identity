import TwoInterpolations
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-! Representatives for monic quotients and the product degree bounds. -/
noncomputable section
namespace DiagonalInterpolation
open Polynomial AdjoinRoot Finset
variable {R : Type} [CommRing R] [Nontrivial R]

def monicCoordinates (f : R[X]) (hf : f.Monic) (ht : 0 < f.natDegree) :
    Coordinates R (AdjoinRoot f) where
  b := root f
  u := f.natDegree - 1
  rep := AdjoinRoot.modByMonicHom hf
  short := by
    intro x
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.modByMonicHom_mk]
    have hne : f ≠ 1 := by intro e; simp [e] at ht
    have := natDegree_modByMonic_lt p hf hne
    omega
  right := by
    intro x
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_leftInverse hf x
  left := by
    intro p hp
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.modByMonicHom_mk]
    exact (modByMonic_eq_self_iff hf).mpr (degree_lt_degree (by omega))

def maxInput (d J t : ℕ) := (J-1)*(d*(t-1)+1)+(t-1)

theorem product_degree (d J t : ℕ) (hd : 1 ≤ d) (hj : 1 ≤ J) (ht : 1 ≤ t) :
    d * maxInput d J t + 1 = (d*(J-1)+1)*(d*(t-1)+1) ∧
    d * maxInput d J t + 1 ≤ d^2*J*t := by
  have e : d * maxInput d J t + 1 = (d*(J-1)+1)*(d*(t-1)+1) := by
    unfold maxInput
    ring
  refine ⟨e,?_⟩
  have aux : ∀ n : ℕ, 1 ≤ n → d*(n-1)+1 ≤ d*n := by
    intro n hn
    calc
      _ ≤ d*(n-1)+d := Nat.add_le_add_left hd _
      _ = d*n := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]
  rw [e]
  exact (Nat.mul_le_mul (aux J hj) (aux t ht)).trans_eq (by ring)

variable {K : Type} [Field K] [Fintype K] {J I : Type}
  [Fintype J] [DecidableEq J] [DecidableEq I]

theorem monic_one (f : R[X]) (hf : f.Monic) (ht : 0 < f.natDegree)
    (q : ℕ) (hq : (2:R)^q = 0) (red : AdjoinRoot f →+* K)
    (hs : Function.Surjective red) (hk : ∀ a, red a = 0 → (2:AdjoinRoot f) ∣ a)
    (hc : Fintype.card J ≤ Fintype.card K) (d : ℕ) :
    ∃ A : Code R J d, ∀ j, (A.input j).natDegree ≤ maxInput d (Fintype.card J) f.natDegree := by
  have hq' : (2:AdjoinRoot f)^q = 0 := by simpa using congrArg (algebraMap R (AdjoinRoot f)) hq
  obtain ⟨node,inv,h⟩ := nodes_of_residue_card q hq' red hs hk hc
  let F := monicCoordinates f hf ht
  exact ⟨F.oneStage node inv h d,F.one_degree node inv h d⟩


theorem monic_two (f : R[X]) (hf : f.Monic) (ht : 0 < f.natDegree)
    (q : ℕ) (hq : (2:R)^q = 0) (red : AdjoinRoot f →+* K)
    (hs : Function.Surjective red) (hk : ∀ a, red a = 0 → (2:AdjoinRoot f) ∣ a)
    (hc : Fintype.card J ≤ Fintype.card K) {d : ℕ}
    (Q : Code R I d) (D : ℕ) (hD : ∀ i, (Q.input i).natDegree ≤ D)
    (hu : d * D < f.natDegree) :
    ∃ A : Code R (J × I) d, ∀ j,
      (A.input j).natDegree ≤ maxInput d (Fintype.card J) f.natDegree := by
  have hq' : (2:AdjoinRoot f)^q = 0 := by simpa using congrArg (algebraMap R (AdjoinRoot f)) hq
  obtain ⟨node,inv,h⟩ := nodes_of_residue_card q hq' red hs hk hc
  let F := monicCoordinates f hf ht
  have hb : d * D ≤ F.u := by change d * D ≤ f.natDegree - 1; omega
  exact ⟨F.twoStage node inv h Q D hD hb,F.two_degree node inv h Q D hD hb⟩

def Code.restrict {A B : Type} [DecidableEq A] [DecidableEq B] {d : ℕ}
    (C : Code R B d) (e : A ↪ B) : Code R A d where
  input i := C.input (e i)
  readout i := C.readout (e i)
  correct := by
    intro a y
    rw [C.correct (fun i => e (a i)) (e y)]
    simp

#print axioms monicCoordinates
#print axioms product_degree
#print axioms monic_one
#print axioms monic_two
#print axioms Code.restrict
end DiagonalInterpolation
end
