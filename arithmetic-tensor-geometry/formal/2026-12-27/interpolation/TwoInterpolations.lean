import OuterNodes
import CoefficientLift

/-! The one- and two-stage polynomial decoding identities of the addendum. -/
noncomputable section
namespace DiagonalInterpolation
open Polynomial Finset
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
variable {d : ℕ}

structure Code (R : Type) [CommRing R] (I : Type) [DecidableEq I] (d : ℕ) where
  input : I → R[X]
  readout : I → R[X] →ₗ[R] R
  correct : ∀ (a : Fin d → I) (y : I),
    readout y (∏ i, input (a i)) = if ∀ i, a i = y then 1 else 0

namespace Coordinates
variable (F : Coordinates R S) (node : J → S) (inv : J → J → S)
    (h : ∀ i j, i ≠ j → (node i - node j) * inv i j = 1)

include h in
theorem select_product (a : Fin d → J) (y : J) :
    (∏ i, (basis node inv (a i)).eval (node y)) = if ∀ i, a i = y then 1 else 0 := by
  simp_rw [basis_eval node inv h]
  rw [prod_ite_zero]
  simp

include h in
theorem one_correct (a : Fin d → J) (y : J) :
    (F.recover d (node y) (∏ i, F.encode d (basis node inv (a i)))).coeff 0 =
      if ∀ i, a i = y then 1 else 0 := by
  rw [F.recover_encode (fun i => basis node inv (a i)),select_product node inv h]
  split
  · have e : F.rep 1 = 1 := by
      simpa using F.left 1 (by simp)
    rw [e]; simp
  · simp

def oneStage (d : ℕ) : Code R J d where
  input j := F.encode d (basis node inv j)
  readout y := (lcoeff R 0).comp (F.recover d (node y))
  correct := F.one_correct node inv h

theorem one_degree (d : ℕ) (i : J) :
    ((F.oneStage node inv h d).input i).natDegree ≤
      (Fintype.card J - 1)*F.width d + F.u := by
  exact (F.encode_deg d _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (basis_deg node inv i)) _)

def outer (Q : I → R[X]) (x : J × I) : S[X] :=
  C (aeval F.b (Q x.2)) * basis node inv x.1

omit [DecidableEq I] in
theorem outer_degree (Q : I → R[X]) (x : J × I) :
    (F.outer node inv Q x).natDegree ≤ Fintype.card J - 1 :=
  (natDegree_C_mul_le _ _).trans (basis_deg node inv _)

omit [DecidableEq I] in
include h in
theorem outer_read (Q : I → R[X]) (a : Fin d → J × I) (y : J)
    (hQ : (∏ i, Q (a i).2).natDegree ≤ F.u) :
    F.recover d (node y) (∏ i, F.encode d (F.outer node inv Q (a i))) =
      if ∀ i, (a i).1 = y then ∏ i, Q (a i).2 else 0 := by
  rw [F.recover_encode (fun i => F.outer node inv Q (a i))]
  simp only [outer,eval_mul,eval_C,prod_mul_distrib]
  rw [select_product node inv h (fun i => (a i).1),←_root_.map_prod]
  split
  · rw [mul_one,F.left _ hQ]
  · simp


include h in
theorem two_correct (Q : Code R I d) (D : ℕ) (hD : ∀ i, (Q.input i).natDegree ≤ D)
    (hu : d*D ≤ F.u) (a : Fin d → J × I) (y : J × I) :
    Q.readout y.2 (F.recover d (node y.1) (∏ i, F.encode d (F.outer node inv Q.input (a i)))) =
      if ∀ i, a i = y then 1 else 0 := by
  have hQ : (∏ i, Q.input (a i).2).natDegree ≤ F.u := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin d, D := sum_le_sum (fun i _ => hD _)
      _ = d * D := by simp
      _ ≤ _ := hu
  rw [F.outer_read node inv h Q.input a y.1 hQ]
  by_cases hy : ∀ i, (a i).1 = y.1
  · rw [if_pos hy,Q.correct (fun i => (a i).2)]
    have he : (∀ i, (a i).2 = y.2) ↔ (∀ i, a i = y) :=
      ⟨fun h' i => Prod.ext (hy i) (h' i),fun h' i => congrArg Prod.snd (h' i)⟩
    simp only [he]
  · have he : ¬(∀ i, a i = y) := fun h' => hy (fun i => congrArg Prod.fst (h' i))
    rw [if_neg hy,map_zero,if_neg he]

def twoStage (Q : Code R I d) (D : ℕ) (hD : ∀ i, (Q.input i).natDegree ≤ D)
    (hu : d*D ≤ F.u) : Code R (J × I) d where
  input j := F.encode d (F.outer node inv Q.input j)
  readout y := (Q.readout y.2).comp (F.recover d (node y.1))
  correct := F.two_correct node inv h Q D hD hu

theorem two_degree (Q : Code R I d) (D : ℕ) (hD : ∀ i, (Q.input i).natDegree ≤ D)
    (hu : d*D ≤ F.u) (x : J × I) :
    ((F.twoStage node inv h Q D hD hu).input x).natDegree ≤
      (Fintype.card J - 1)*F.width d + F.u := by
  exact (F.encode_deg d _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (F.outer_degree node inv Q.input x)) _)

#print axioms select_product
#print axioms one_correct
#print axioms oneStage
#print axioms one_degree
#print axioms outer_degree
#print axioms outer_read
#print axioms two_correct
#print axioms twoStage
#print axioms two_degree
end Coordinates
end DiagonalInterpolation
end
