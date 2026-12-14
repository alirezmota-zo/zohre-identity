import Geometry.WalshDecode

/-! # The integer leading rows for powers of affine forms

Multiplying the parameter transform by d+1 avoids any division,
including in the empty ordinary support case. -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Depth Walsh Interpolation Matrix Finset Isolation
open scoped Classical
variable {n q a B d e L H : ℕ}

def wt (x : Tag n) : ℕ := ∑ i, bval (x i)

lemma wt_le (x : Tag n) : wt x ≤ n := by
  have h (i : Fin n) : bval (x i) ≤ 1 := by unfold bval; split <;> decide
  simpa using (sum_le_sum (s:=univ) (fun i _ => h i))

def ff (d : ℕ) (x : Tag a) (j : Fin (a+1)) : ℤ :=
  if h : j.val < a then (d.descFactorial (wt x-1) : ℤ) * bval (x ⟨j.val,h⟩)
  else d.descFactorial (wt x)

def adapt (d : ℕ) (c : Fin (a+1) → ℚ) (j : Fin (a+1)) : ℚ :=
  if j.val < a then (↑(d+1:ℕ):ℚ) * c j + c (Fin.last a) else c (Fin.last a)

lemma adapt_local (c : Fin (a+1) → ℚ) (hc : ∀ i, Local (c i)) (j : Fin (a+1)) :
    Local (adapt d c j) := by
  unfold adapt
  split
  · have h : Local ((d+1 : ℕ):ℚ) := by simpa using Local.int (d+1:ℕ)
    exact (h.mul (hc j)).add (hc _)
  · exact hc _

lemma ff_expand (hd : a ≤ d) (x : Tag a) (c : Fin (a+1) → ℚ) :
    (∑ i, (ff d x i:ℚ) * adapt d c i) =
      ((d+1).descFactorial (wt x):ℚ) *
      ((∑ j : Fin a, (bval (x j):ℚ) * c j.castSucc) + c (Fin.last a)) := by
  have hw : wt x ≤ d := (wt_le x).trans hd
  have hk : (∑ j : Fin a, (bval (x j):ℚ)) = (wt x:ℚ) := by simp [wt]
  have h₁ : (d.descFactorial (wt x):ℚ) + (d.descFactorial (wt x-1):ℚ) * wt x =
      ((d+1).descFactorial (wt x):ℚ) := by
    cases he : wt x with
    | zero => simp
    | succ k =>
      rw [Nat.succ_descFactorial_succ,Nat.descFactorial_succ, Nat.succ_sub_one]
      push_cast [Nat.cast_sub (by omega : k ≤ d)]
      ring
  have h₂ (i : Fin a) :
      (d.descFactorial (wt x-1):ℚ) * (bval (x i):ℚ) * (↑(d+1:ℕ):ℚ) =
        ((d+1).descFactorial (wt x):ℚ) * bval (x i) := by
    have hi : bval (x i) ≤ wt x := single_le_sum (f:=fun j => bval (x j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    cases he : wt x with
    | zero => rw [show bval (x i)=0 by omega]; simp
    | succ k => rw [Nat.succ_descFactorial_succ, Nat.succ_sub_one]; push_cast; ring
  rw [Fin.sum_univ_castSucc]
  have hj (i : Fin a) :
      (ff d x i.castSucc:ℚ) * adapt d c i.castSucc =
        ((d+1).descFactorial (wt x):ℚ) * ((bval (x i):ℚ) * c i.castSucc) +
        (d.descFactorial (wt x-1):ℚ) * (bval (x i):ℚ) * c (Fin.last a) := by
    simp only [ff,Fin.val_castSucc,i.isLt,dif_pos,Int.cast_mul,Int.cast_natCast,adapt,if_true]
    rw [mul_add,←mul_assoc, h₂,mul_assoc]
  simp_rw [hj]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,hk]
  simp only [ff,adapt,Fin.val_last,lt_self_iff_false,dite_false,if_false,Int.cast_natCast]
  rw [←h₁]
  ring

def diagInt (w : Draw q (2^B)) (z : Tag q) : ℤ :=
  ∏ i, if z i then point w i else 1

lemma diagInt_cast (w : Draw q (2^B)) (z : Tag q) : (diagInt w z : ℚ) = Interpolation.diag z (point w) := by
  simp [diagInt,Interpolation.diag,apply_ite]

def leading (d e : ℕ) (ws : List (Draw q (2^B))) (x : Bits (a+q)) (j : Col a ws.length) : ℤ :=
  (e.descFactorial (wt (rightBits x)):ℤ) * diagInt (ws.get j.1) (rightBits x) * ff d (leftBits x) j.2

def scale (d e : ℕ) (x : Bits (a+q)) : ℕ :=
  e.descFactorial (wt (rightBits x)) * (d+1).descFactorial (wt (leftBits x))

def params (d : ℕ) (c : Col a L → ℚ) (j : Col a L) := adapt d (fun i => c (j.1,i)) j.2

lemma block_transform {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (hd : a ≤ d)
    (ws : List (Draw q (2^B))) (c : Col a ws.length → ℚ) (x : Bits (a+q)) :
    (∑ j, (leading d e ws x j:ℚ) * params d c j) =
      (scale d e x:ℚ) * ∑ j : Col a ws.length,
        drawBlock (walshMatrix a u (addr u x)) (ws.get j.1) (rightBits x) j.2 * c j := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have hh (i : Fin a) : walshMatrix a u (addr u x) (rightBits x) i.castSucc =
      bval (leftBits x i) := by
    simp [walshMatrix,addr_int hu,code_digit]
  have ht : walshMatrix a u (addr u x) (rightBits x) (Fin.last a)=1 := by simp [walshMatrix]
  simp only [leading,params,drawBlock,of_apply,Int.cast_mul,Int.cast_natCast,diagInt_cast,mul_assoc,
    ←Finset.mul_sum]
  rw [ff_expand hd (leftBits x) (fun i => c (j,i)),Fin.sum_univ_castSucc]
  simp only [hh,ht,one_mul,scale,Nat.cast_mul]
  ring


lemma scale_inverse (hd : a ≤ d) (he : q ≤ e) (hd' : d+1 ≤ 2^H) (he' : e ≤ 2^H)
    (x : Bits (a+q)) :
    ∃ v : ℚ, Local v ∧ (scale d e x:ℚ)*v=2^(H*(a+q)) := by
  have hs : 0 < scale d e x := Nat.mul_pos
    (Nat.descFactorial_pos.mpr ((wt_le _).trans he))
    (Nat.descFactorial_pos.mpr ((wt_le _).trans (Nat.le_succ_of_le hd)))
  have hb : scale d e x ≤ 2^(H*(a+q)) := by
    rw [pow_mul]
    apply le_trans (b:=(2^H)^(wt (rightBits x) + wt (leftBits x)))
    · rw [pow_add]
      exact Nat.mul_le_mul ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left he' _))
        ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left hd' _))
    · exact Nat.pow_le_pow_right (by positivity) (by
        have := wt_le (rightBits x)
        have := wt_le (leftBits x)
        omega)
  simpa using small_den (H*(a+q)) (scale d e x) (by omega) (by simpa using hb)

lemma leading_rational {u : Fin q → ℤ} (hu : ∀ i, 0 < u i)
    (hd : a ≤ d) (he : q ≤ e) (hd' : d+1 ≤ 2^H) (he' : e ≤ 2^H)
    {ws : List (Draw q (2^B))} {t : ℕ} (p : Fin (2^q) ≃ Tag q)
    (h : Solves (rowPicker p) (walshMatrix a u t) ws n) (z : Bits (a+q) → ℤ) :
    ∃ c : Col a ws.length → ℚ, (∀ j, Local (c j)) ∧ ∀ x : Bits (a+q), addr u x=t →
      (∑ j, (leading d e ws x j:ℚ) * c j) = (2:ℚ)^(n+H*(a+q))*z x := by
  choose v hv hve using scale_inverse hd he hd' he'
  let pred := fun (r : Tag q) (x : Bits (a+q)) => addr u x=t ∧ rightBits x=r
  let y := fun r => if h : ∃ x, pred r x then v h.choose * z h.choose else 0
  have hy (r : Tag q) : Local (y r) := by
    unfold y; split
    · exact (hv _).mul (Local.int _)
    · exact Local.zero
  have hy' (x : Bits (a+q)) (hx : addr u x=t) : y (rightBits x) = v x*z x := by
    have hh : ∃ x', pred (rightBits x) x' := ⟨x,hx,rfl⟩
    rw [show y (rightBits x) = _ from dif_pos hh]
    rw [row_inj hu (hh.choose_spec.1.trans hx.symm) hh.choose_spec.2]
  obtain ⟨c,hc,hc'⟩ := solve_tags p h y hy
  refine ⟨params d c,fun j => adapt_local _ (fun i => hc (j.1,i)) j.2,fun x hx => ?_⟩
  rw [block_transform hu hd, hx, hc',hy' x hx,pow_add,←hve x]
  ring

lemma leading_integer {u : Fin q → ℤ} (hu : ∀ i, 0 < u i)
    (hd : a ≤ d) (he : q ≤ e) (hd' : d+1 ≤ 2^H) (he' : e ≤ 2^H)
    {ws : List (Draw q (2^B))} {t : ℕ} (p : Fin (2^q) ≃ Tag q)
    (h : Solves (rowPicker p) (walshMatrix a u t) ws n) (z : Bits (a+q) → ℤ) :
    ∃ (c : Col a ws.length → ℤ) (r : ℤ), ∀ x : Bits (a+q), addr u x=t →
      total (fun j => leading d e ws x j * c j) univ.toList = (1+2*r)*2^(n+H*(a+q))*z x := by
  obtain ⟨c,hc,hc'⟩ := leading_rational hu hd he hd' he' p h z
  obtain ⟨b,r,hb⟩ := clear_den c hc
  refine ⟨b,r,fun x hx => ?_⟩
  rw [total_univ]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  have heq (j : Col a ws.length) :
      (leading d e ws x j:ℚ) * b j = (1+2*(r:ℚ)) * ((leading d e ws x j:ℚ)*c j) := by
    rw [hb]; ring
  simp_rw [heq]
  rw [←Finset.mul_sum,hc' x hx]
  ring

end TensorLimits.WalshDecode
