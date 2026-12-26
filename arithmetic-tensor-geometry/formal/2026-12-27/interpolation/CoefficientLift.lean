import KroneckerDecode

/-! Bounded polynomial representatives over a commutative coefficient ring. -/
noncomputable section
namespace DiagonalInterpolation
open Polynomial Finset
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

structure Coordinates (R S : Type) [CommRing R] [CommRing S] [Algebra R S] where
  b : S
  u : ℕ
  rep : S →ₗ[R] R[X]
  short : ∀ x, (rep x).natDegree ≤ u
  right : ∀ x, aeval b (rep x) = x
  left : ∀ p : R[X], p.natDegree ≤ u → rep (aeval b p) = p

namespace Coordinates
variable (F : Coordinates R S)

def lift (p : S[X]) : R[X][X] :=
  ∑ i ∈ p.support, monomial i (F.rep (p.coeff i))

theorem lift_coeff (p : S[X]) (i : ℕ) :
    (F.lift p).coeff i = F.rep (p.coeff i) := by
  unfold lift
  rw [finset_sum_coeff]
  simp only [coeff_monomial]
  by_cases hi : i ∈ p.support
  · simp [hi]
  · have hz : p.coeff i = 0 := by simpa using hi
    simp [hi,hz]

theorem lift_map (p : S[X]) :
    Polynomial.map (aeval F.b).toRingHom (F.lift p) = p := by
  ext i
  rw [coeff_map,F.lift_coeff]
  exact F.right _

theorem lift_deg (p : S[X]) : (F.lift p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [F.lift_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]

def width (d : ℕ) := d * F.u + 1

def encode (d : ℕ) (p : S[X]) : R[X] := pack (F.width d) (F.lift p)

theorem encode_deg (d : ℕ) (p : S[X]) :
    (F.encode d p).natDegree ≤ p.natDegree * F.width d + F.u := by
  apply pack_degree _ _ _ (F.lift_deg p)
  intro i
  rw [F.lift_coeff]
  exact F.short _

theorem decode_encode {d : ℕ} (p : Fin d → S[X]) (x : S) :
    decode (F.width d) F.b x (∏ i, F.encode d (p i)) = ∏ i, (p i).eval x := by
  simp only [encode,←_root_.map_prod]
  have hd : ∀ i, ((∏ j, F.lift (p j)).coeff i).natDegree < F.width d := by
    intro i
    have hc := coeff_width_prod (fun j => F.lift (p j)) univ F.u
      (fun j k => by rw [F.lift_coeff]; exact F.short _) i
    simpa [width] using Nat.lt_succ_of_le hc
  rw [decode_pack _ _ _ _ hd,eval₂_eq_eval_map,Polynomial.map_prod,eval_prod]
  simp only [lift_map]

def recover (d : ℕ) (x : S) : R[X] →ₗ[R] R[X] :=
  F.rep.comp (decode (F.width d) F.b x)

theorem recover_encode {d : ℕ} (p : Fin d → S[X]) (x : S) :
    F.recover d x (∏ i, F.encode d (p i)) = F.rep (∏ i, (p i).eval x) := by
  rw [recover,LinearMap.comp_apply,F.decode_encode]

#print axioms lift_coeff
#print axioms lift_map
#print axioms lift_deg
#print axioms encode_deg
#print axioms decode_encode
#print axioms recover_encode
end Coordinates
end DiagonalInterpolation
end
