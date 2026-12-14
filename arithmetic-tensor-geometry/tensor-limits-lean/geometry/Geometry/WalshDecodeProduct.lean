import Geometry.WalshDecodePower

/-! # Squarefree coefficients of the product of both powered forms -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset Interpolation Isolation
open scoped Classical
variable {n a q d e g B : ℕ}

def front (h : n=a+q) (x : Bits n) : Tag a := fun i => mask x ⟨i.val, by omega⟩
def back (h : n=a+q) (x : Bits n) : Tag q := fun i => mask x ⟨a+i.val, by omega⟩

lemma front_cons (h : n+1=(a+1)+q) (b : Bool) (x : Bits n) :
    front h (.cons b x) = Fin.cons b (front (show n=a+q by omega) x) := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (Fin.cons b (mask x) : Tag (n+1)) (Fin.succ (⟨i.val,by omega⟩ : Fin n)) = _
    rw [Fin.cons_succ,Fin.cons_succ]; rfl

lemma back_cons (h : n+1=(a+1)+q) (b : Bool) (x : Bits n) :
    back h (.cons b x) = back (show n=a+q by omega) x := by
  ext i
  have hi : (⟨a+1+i.val,by omega⟩ : Fin (n+1)) = Fin.succ (⟨a+i.val,by omega⟩ : Fin n) := by
    ext; simp; omega
  simp only [back,mask,hi,Fin.cons_succ]

lemma diff_bits (x : Bits n) (f : Tag n → ℤ) :
    Bits.transform (fun y => f (mask y)) x = diff (mask x) f := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b
    · simp only [Bits.transform,mask,diff,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,if_false]
      exact ih (fun y => f (Fin.cons false y))
    · simp only [Bits.transform,mask,diff,Fin.cons_zero,Fin.cons_succ,if_true]
      exact ih (fun y => f (Fin.cons true y)-f (Fin.cons false y))

lemma split_product (h : n=a+q) (x : Bits n) (f : Tag a → ℤ) (v : Tag q → ℤ) :
    Bits.transform (fun y => f (front h y)*v (back h y)) x =
      diff (front h x) f * diff (back h x) v := by
  induction a generalizing n with
  | zero =>
    have hnq : n=q := by omega
    subst q
    have hf (x : Bits n) : front (show n=0+n by omega) x = Fin.elim0 := by
      ext i; exact Fin.elim0 i
    have hb (x : Bits n) : back (show n=0+n by omega) x = mask x := by ext i; simp [back]
    simp only [hf,hb,diff]
    exact (diff_bits x (fun z => f Fin.elim0 * v z)).trans (diff_mul _ _ _)
  | succ a ih =>
    cases x with
    | nil => omega
    | cons b x =>
      cases b
      · simp only [Bits.transform,front_cons,back_cons,diff,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,if_false]
        exact ih (by omega) x (fun z => f (Fin.cons false z))
      · simp only [Bits.transform,front_cons,back_cons,diff,Fin.cons_zero,Fin.cons_succ,if_true,←sub_mul]
        exact ih (by omega) x (fun z => f (Fin.cons true z)-f (Fin.cons false z))

def ordinary (g d : ℕ) (j : Fin (a+1)) (y : Tag a) : ℤ :=
  (if h : j.val < a then 2^(g*2^j.val) * (if y ⟨j.val,h⟩ then 1 else 0) else 1) *
    affine g (fun i => 2^i.val) (fun _ => 1) y ^ d

lemma ordinary_rows (g d : ℕ) (j : Fin (a+1)) (x : Tag a) :
    Stripped g (grade (fun i => 2^i.val) x) (diff x (ordinary g d j)) (ff d x j) := by
  have hu : ∀ i : Fin a, 0 < (2:ℕ)^i.val := fun _ => by positivity
  let f := fun y : Tag a => affine g (fun i => 2^i.val) (fun _ => 1) y ^ d
  have h (x : Tag a) := power_rows (g:=g) hu (fun _ => 1) d x
  cases j using Fin.lastCases with
  | last =>
    have hh : ordinary g d (Fin.last a) = f := by ext; simp [ordinary,f]
    rw [hh]
    simpa [ff,mult] using h x
  | cast i =>
    have hh := strip_coordinate hu (fun _ => 1) f d h x i
    have he : ordinary g d i.castSucc = fun y => (2:ℤ)^(g*2^i.val)*(if y i then f y else 0) := by
      ext y
      simp [ordinary,f]
    rw [he,diff_mul,diff_coordinate]
    simpa [ff,mult,mul_comm] using hh

lemma grade_code (x : Tag n) : (grade (fun i => 2^i.val) x : ℤ) = code x := by
  induction n with
  | zero => simp [grade,code]
  | succ n ih =>
    rw [code,←ih (fun i => x i.succ)]
    unfold grade
    rw [Fin.sum_univ_succ]
    push_cast
    rw [Finset.mul_sum]
    simp [pow_succ',mul_ite]

def term (g d e : ℕ) (u : Fin q → ℤ) (ws : List (Draw q (2^B))) (j : Col a ws.length)
    (y : Bits (a+q)) : ℤ :=
  ordinary g d j.2 (leftBits y) *
    affine g (fun i => (u i).toNat) (point (ws.get j.1)) (rightBits y) ^ e

lemma term_rows {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (ws : List (Draw q (2^B)))
    (j : Col a ws.length) (x : Bits (a+q)) :
    Stripped g (addr u x) (Bits.transform (term g d e u ws j) x) (leading d e ws x j) := by
  have he : addr u x = grade (fun i => 2^i.val) (leftBits x) +
      grade (fun i => (u i).toNat) (rightBits x) := by
    apply Int.ofNat_inj.mp
    rw [addr_int hu,Nat.cast_add,grade_code]
    simp [dot,grade,Int.toNat_of_nonneg (hu _).le]
  rw [he]
  have ht : ∀ i, 0 < (u i).toNat := by intro i; have := hu i; omega
  have hh := (ordinary_rows g d j.2 (leftBits x)).mul
    (power_rows ht (point (ws.get j.1)) e (rightBits x))
  have hs := split_product (a:=a) (q:=q) rfl x (ordinary g d j.2)
    (fun y => affine g (fun i => (u i).toNat) (point (ws.get j.1)) y ^ e)
  have hs' : Bits.transform (term g d e u ws j) x =
      diff (leftBits x) (ordinary g d j.2) * diff (rightBits x)
        (fun y => affine g (fun i => (u i).toNat) (point (ws.get j.1)) y ^ e) := hs
  rw [hs']
  unfold leading
  rw [mul_comm _ (ff _ _ _)]
  exact hh

end TensorLimits.WalshDecode
