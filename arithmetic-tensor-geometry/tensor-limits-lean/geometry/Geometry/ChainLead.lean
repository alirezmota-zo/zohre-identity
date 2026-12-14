import Geometry.ChainBase

/-! # Integer row witnesses for general tag multipliers

The tag factor may depend on the entire tag. Its positivity and size suffice
for the odd-denominator bound. Unused channels can receive zero coefficients.
-/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Depth Walsh Interpolation Matrix Finset Isolation
open scoped Classical
variable {n q a B d L H R : ℕ}

def cLeading (d : ℕ) (C : Tag q → ℕ) (ws : List (Draw q (2^B))) (x : Bits (a+q))
    (j : Col a ws.length) : ℤ :=
  (C (rightBits x):ℤ) * diagInt (ws.get j.1) (rightBits x) * ff d (leftBits x) j.2

def cScale (d : ℕ) (C : Tag q → ℕ) (x : Bits (a+q)) : ℕ :=
  C (rightBits x) * (d+1).descFactorial (wt (leftBits x))

lemma cBlock_transform (C : Tag q → ℕ) {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (hd : a ≤ d)
    (ws : List (Draw q (2^B))) (c : Col a ws.length → ℚ) (x : Bits (a+q)) :
    (∑ j, (cLeading d C ws x j:ℚ) * params d c j) =
      (cScale d C x:ℚ) * ∑ j : Col a ws.length,
        drawBlock (walshMatrix a u (addr u x)) (ws.get j.1) (rightBits x) j.2 * c j := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have hh (i : Fin a) : walshMatrix a u (addr u x) (rightBits x) i.castSucc =
      bval (leftBits x i) := by
    simp [walshMatrix,addr_int hu,code_digit]
  have ht : walshMatrix a u (addr u x) (rightBits x) (Fin.last a)=1 := by simp [walshMatrix]
  simp only [cLeading,params,drawBlock,of_apply,Int.cast_mul,Int.cast_natCast,diagInt_cast,mul_assoc,
    ←Finset.mul_sum]
  rw [ff_expand hd (leftBits x) (fun i => c (j,i)),Fin.sum_univ_castSucc]
  simp only [hh,ht,one_mul,cScale,Nat.cast_mul]
  ring


lemma cScale_inverse (hd : a ≤ d) (hd' : d+1 ≤ 2^H) {C : Tag q → ℕ}
    (hC : ∀ z, 0 < C z) (hC' : ∀ z, C z ≤ 2^R) (x : Bits (a+q)) :
    ∃ v : ℚ, Local v ∧ (cScale d C x:ℚ)*v=2^(H*(a+q)+R) := by
  have hs : 0 < cScale d C x := Nat.mul_pos (hC _)
    (Nat.descFactorial_pos.mpr ((wt_le _).trans (Nat.le_succ_of_le hd)))
  have hb : cScale d C x ≤ 2^(H*(a+q)+R) := by
    rw [Nat.add_comm _ R,pow_add,pow_mul]
    apply Nat.mul_le_mul (hC' _)
    apply le_trans ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left hd' _))
    exact Nat.pow_le_pow_right (by positivity) ((wt_le _).trans (Nat.le_add_right ..))
  simpa using small_den (H*(a+q)+R) (cScale d C x) (by omega) (by simpa using hb)

lemma cLeading_rational {u : Fin q → ℤ} (hu : ∀ i, 0 < u i)
    (hd : a ≤ d) (hd' : d+1 ≤ 2^H) {C : Tag q → ℕ}
    (hC : ∀ z, 0 < C z) (hC' : ∀ z, C z ≤ 2^R)
    {ws : List (Draw q (2^B))} {t : ℕ} (p : Fin (2^q) ≃ Tag q)
    (h : Solves (rowPicker p) (walshMatrix a u t) ws n) (z : Bits (a+q) → ℤ) :
    ∃ c : Col a ws.length → ℚ, (∀ j, Local (c j)) ∧ ∀ x : Bits (a+q), addr u x=t →
      (∑ j, (cLeading d C ws x j:ℚ) * c j) = (2:ℚ)^(n+H*(a+q)+R)*z x := by
  choose v hv hve using cScale_inverse hd hd' hC hC'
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
  rw [cBlock_transform C hu hd, hx, hc',hy' x hx,add_assoc n _ R,pow_add,←hve x]
  ring

lemma cLeading_integer {u : Fin q → ℤ} (hu : ∀ i, 0 < u i)
    (hd : a ≤ d) (hd' : d+1 ≤ 2^H) {C : Tag q → ℕ}
    (hC : ∀ z, 0 < C z) (hC' : ∀ z, C z ≤ 2^R)
    {ws : List (Draw q (2^B))} {t : ℕ} (p : Fin (2^q) ≃ Tag q)
    (h : Solves (rowPicker p) (walshMatrix a u t) ws n) (z : Bits (a+q) → ℤ) :
    ∃ (c : Col a ws.length → ℤ) (r : ℤ), ∀ x : Bits (a+q), addr u x=t →
      total (fun j => cLeading d C ws x j * c j) univ.toList = (1+2*r)*2^(n+H*(a+q)+R)*z x := by
  obtain ⟨c,hc,hc'⟩ := cLeading_rational hu hd hd' hC hC' p h z
  obtain ⟨b,r,hb⟩ := clear_den c hc
  refine ⟨b,r,fun x hx => ?_⟩
  rw [total_univ]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  have heq (j : Col a ws.length) :
      (cLeading d C ws x j:ℚ) * b j = (1+2*(r:ℚ)) * ((cLeading d C ws x j:ℚ)*c j) := by
    rw [hb]; ring
  simp_rw [heq]
  rw [←Finset.mul_sum,hc' x hx]
  ring

/-- Push the coefficients through any choice of channels, adding at collisions. -/
lemma extend_col {J : ℕ} (φ : Fin L → Fin J) (c : Col a L → ℤ) :
    ∃ c' : Col a J → ℤ, ∀ F : Col a J → ℤ,
      total (fun j => F j * c' j) univ.toList =
        total (fun j : Col a L => F (φ j.1,j.2) * c j) univ.toList := by
  refine ⟨fun j => ∑ i : Col a L, if (φ i.1,i.2) = j then c i else 0,fun F => ?_⟩
  rw [total_univ,total_univ]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

end TensorLimits.WalshDecode
