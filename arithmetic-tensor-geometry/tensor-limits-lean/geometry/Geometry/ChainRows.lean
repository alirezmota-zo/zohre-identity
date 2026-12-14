import Geometry.ChainTerm
import Geometry.ChainScore
import Geometry.ChainPeel

/-! # Refined groups and transformed rows for the shared chain

The residue of a group index records the number of exceptional bits.
The quotient is the original group address. -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset Interpolation Isolation
open scoped Classical
variable {a q : ℕ}

def Utag (u : Fin q → ℤ) (i : Fin q) := (q+1)*(u i).toNat+1

def cGroup (u : Fin q → ℤ) (x : Bits (a+q)) := (q+1)*addr u x + wt (rightBits x)

lemma cGroup_mod (u : Fin q → ℤ) (x : Bits (a+q)) :
    cGroup u x % (q+1) = wt (rightBits x) := by
  rw [cGroup, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (wt_le _))]

lemma cGroup_div (u : Fin q → ℤ) (x : Bits (a+q)) :
    cGroup u x / (q+1) = addr u x := by
  rw [cGroup, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_of_le (wt_le _)),
    add_zero]

lemma cGroup_lt {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (x : Bits (a+q)) : cGroup u x < (q+1)*2^(a+1) := by
  have h := Nat.mul_le_mul_left (q+1) (Nat.succ_le_of_lt (addr_lt hu hs x))
  rw [Nat.mul_succ] at h
  have := wt_le (rightBits x)
  unfold cGroup
  omega

lemma grade_Utag (u : Fin q → ℤ) (z : Tag q) :
    grade (Utag u) z = (q+1) * grade (fun i => (u i).toNat) z + wt z := by
  unfold grade wt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by cases z i <;> simp [Utag, bval])

lemma cGroup_grade {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (x : Bits (a+q)) :
    cGroup u x = (q+1)*grade (fun i => 2^i.val) (leftBits x) + grade (Utag u) (rightBits x) := by
  have he : addr u x = grade (fun i => 2^i.val) (leftBits x) +
      grade (fun i => (u i).toNat) (rightBits x) := by
    apply Int.ofNat_inj.mp
    rw [addr_int hu,Nat.cast_add,grade_code]
    simp [dot,grade,Int.toNat_of_nonneg (hu _).le]
  rw [cGroup, he, grade_Utag, Nat.mul_add, add_assoc]

private lemma ordinary_peel {H g : ℕ} (hg : H ≤ g) (q d : ℕ) (j : Fin (a+1)) (x : Tag a) :
    Peel g H ((q+1)*grade (fun i => 2^i.val) x) 0
      (diff x (ordinary (g*(q+1)) d j)) (ff d x j) := by
  obtain ⟨r, hr⟩ := ordinary_rows (g*(q+1)) d j x
  have h := hg.trans (Nat.le_mul_of_pos_right g (Nat.succ_pos q))
  refine ⟨2^(g*(q+1)-H)*r, ?_⟩
  rw [Nat.mul_zero, pow_zero, one_mul, hr, ←Nat.mul_assoc, ←mul_assoc (2^H : ℤ),
    ←pow_add, Nat.add_sub_of_le h]

lemma chain_rows {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) {v : ℕ → Fin q → ℤ}
    {g H d J : ℕ} (hg : H ≤ g) (hgJ : H*J ≤ g) (j : Col a J) (x : Bits (a+q)) (A : ℤ)
    (h : Peel g H (grade (Utag u) (rightBits x)) (cScore j.1.val (wt (rightBits x)))
      (diff (rightBits x) (tower g H (Utag u) v j.1.val)) A) :
    ∃ r : ℤ, Bits.transform (chainTerm (g*(q+1)) g H d (Utag u) v j) x =
      2^(g*cGroup u x - H*cScore j.1.val (cGroup u x % (q+1))) *
        (A*ff d (leftBits x) j.2+2^H*r) := by
  have hs : Bits.transform (chainTerm (g*(q+1)) g H d (Utag u) v j) x =
      diff (leftBits x) (ordinary (g*(q+1)) d j.2) *
      diff (rightBits x) (tower g H (Utag u) v j.1.val) :=
    split_product (a:=a) (q:=q) rfl x (ordinary (g*(q+1)) d j.2) (tower g H (Utag u) v j.1.val)
  have hp := (ordinary_peel hg q d j.2 (leftBits x)).mul h
  rw [← cGroup_grade hu, zero_add, mul_comm (ff _ _ _)] at hp
  rw [hs, cGroup_mod]
  apply hp.extract
  calc
    _ ≤ H*(j.1.val * wt (rightBits x)) := Nat.mul_le_mul_left _ (cScore_le _ _)
    _ = H*j.1.val * wt (rightBits x) := (Nat.mul_assoc ..).symm
    _ ≤ g*cGroup u x := Nat.mul_le_mul
      ((Nat.mul_le_mul_left H j.1.isLt.le).trans hgJ) (Nat.le_add_left ..)

end TensorLimits.WalshDecode
