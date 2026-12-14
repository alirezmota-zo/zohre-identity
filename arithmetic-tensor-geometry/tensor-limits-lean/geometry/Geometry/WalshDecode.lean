import Geometry.BlockDepthFull
import TensorLimits.Decode

/-! # Boolean rows and common odd denominators for Walsh interpolation -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Depth Walsh Interpolation Matrix Finset Isolation
open scoped Classical
variable {n q a B : ℕ} {β : Type}

def mask : {n : ℕ} → Bits n → Tag n
  | 0, .nil => Fin.elim0
  | _+1, .cons b x => Fin.cons b (mask x)

lemma mask_inj : Function.Injective (@mask n) := by
  intro x
  induction x with
  | nil => intro y _; cases y; rfl
  | cons b x ih =>
    intro y he
    cases y with
    | cons c y =>
      have hb := congrFun he 0
      simp [mask] at hb
      have ht : mask x = mask y := by
        ext i
        simpa [mask] using congrFun he i.succ
      rw [hb,ih ht]

def leftBits (x : Bits (a+q)) : Tag a := fun i => mask x (Fin.castAdd q i)
def rightBits (x : Bits (a+q)) : Tag q := fun i => mask x (Fin.natAdd a i)

def code : {n : ℕ} → Tag n → ℤ
  | 0, _ => 0
  | _+1, x => (if x 0 then 1 else 0) + 2 * code (fun i => x i.succ)

lemma code_bound (x : Tag n) : 0 ≤ code x ∧ code x < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := ih (fun i => x i.succ)
    rw [code,pow_succ]
    split <;> omega

def bval (x : Bool) : ℕ := if x then 1 else 0

lemma code_digit (x : Tag n) (i : Fin n) : digit (code x) i.val = bval (x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [code]
      have h (a : ℤ) (b : Bool) : digit ((if b then 1 else 0) + 2*a) 0 = bval b := by
        cases b <;> simp [digit,bval,Int.add_emod]
      exact h _ _
    | succ i =>
      rw [Fin.val_succ,digit_succ,code]
      have h (a : ℤ) (b : Bool) : ((if b then 1 else 0) + 2*a)/2 = a := by
        cases b <;> simp; omega
      rw [h]
      exact ih _ _

def addr (u : Fin q → ℤ) (x : Bits (a+q)) : ℕ :=
  (code (leftBits x) + dot (rightBits x) u).toNat

lemma addr_int {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (x : Bits (a+q)) :
    (addr u x : ℤ) = code (leftBits x) + dot (rightBits x) u := by
  apply Int.toNat_of_nonneg
  apply add_nonneg (code_bound _).1
  exact Finset.sum_nonneg (fun i _ => by split; exact (hu i).le; exact le_rfl)

lemma addr_lt {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (x : Bits (a+q)) : addr u x < 2^(a+1) := by
  have hh : dot (rightBits x) u ≤ ∑ i, u i :=
    sum_le_sum (fun i _ => by split; exact le_rfl; exact (hu i).le)
  have hh' : (addr u x : ℤ) < 2^(a+1) := by
    rw [addr_int hu,pow_succ]
    have := (code_bound (leftBits x)).2
    omega
  exact_mod_cast hh'

lemma row_inj {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) {x y : Bits (a+q)}
    (ha : addr u x = addr u y) (hz : rightBits x = rightBits y) : x=y := by
  have h := congrArg (fun m : ℕ => (m:ℤ)) ha
  dsimp only at h
  rw [addr_int hu,addr_int hu,hz,add_left_inj] at h
  apply mask_inj
  ext i
  cases i using Fin.addCases with
  | left i =>
    have h' := congrArg (fun t => digit t i.val) h
    simp only [code_digit] at h'
    change leftBits x i = leftBits y i
    cases he : leftBits x i <;> cases he' : leftBits y i <;> simp_all [bval]
  | right i => exact congrFun hz i

lemma total_univ [Fintype β] (f : β → ℤ) : total f univ.toList = ∑ j, f j := by
  have aux (l : List β) (h : l.Nodup) : total f l = ∑ j ∈ l.toFinset, f j := by
    induction l with
    | nil => simp [total]
    | cons b l ih =>
      rw [List.nodup_cons] at h
      rw [total,List.toFinset_cons,sum_insert (by simpa using h.1),ih h.2]
  simpa using aux univ.toList (nodup_toList _)

lemma clear_den [Fintype β] (x : β → ℚ) (hx : ∀ j, Local (x j)) :
    ∃ (c : β → ℤ) (d : ℤ), ∀ j, (c j:ℚ) = (1+2*d)*x j := by
  choose m u hu he using hx
  have hp (s : Finset β) : (∏ j ∈ s, u j) % 2 = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih => rw [prod_insert hb,Int.mul_emod,hu,ih]; rfl
  let d := (∏ j, u j)/2
  have hd : 1+2*(d:ℚ) = ((∏ j, u j : ℤ):ℚ) := by
    exact_mod_cast (show 1+2*d = ∏ j, u j by have := hp univ; unfold d; omega)
  refine ⟨fun j => m j * ∏ i ∈ univ.erase j, u i,d,fun j => ?_⟩
  rw [hd,←mul_prod_erase univ u (mem_univ j),Int.cast_mul,Int.cast_mul,←he]
  ring


abbrev Col (a L : ℕ) := Fin L × Fin (a+1)

lemma block_coefficients (V : Matrix (Tag q) (Fin (a+1)) ℚ)
    (ws : List (Draw q (2^B))) {Y : Matrix (Tag q) (Fin 1) ℚ} (hy : BlockImage V ws Y) :
    ∃ c : Col a ws.length → ℚ, (∀ j, Local (c j)) ∧ ∀ z,
      Y z 0 = ∑ j : Col a ws.length, drawBlock V (ws.get j.1) z j.2 * c j := by
  induction ws generalizing Y with
  | nil =>
    rw [BlockImage] at hy
    subst Y
    refine ⟨fun _ => 0, fun _ => Local.zero,fun z => ?_⟩
    simp
  | cons w ws ih =>
    rw [BlockImage] at hy
    obtain ⟨U,Z,hu,hz,rfl⟩ := hy
    obtain ⟨c,hc,he⟩ := ih hz
    let v : Fin (ws.length+1) → Fin (a+1) → ℚ := Fin.cons (fun i => U i 0) (fun k i => c (k,i))
    refine ⟨fun j => v j.1 j.2,?_,fun z => ?_⟩
    · rintro ⟨j,i⟩
      change Local (v j i)
      cases j using Fin.cases with
      | zero => simpa [v] using hu i 0
      | succ j => simpa [v] using hc (j,i)
    rw [Fintype.sum_prod_type]
    change _ = ∑ k : Fin (ws.length+1), ∑ i, drawBlock V ((w::ws).get k) z i * v k i
    rw [Fin.sum_univ_succ,Matrix.add_apply,Matrix.mul_apply,he,Fintype.sum_prod_type]
    simp [v]

lemma solve_tags {V : Matrix (Tag q) (Fin (a+1)) ℚ} {ws : List (Draw q (2^B))}
    (p : Fin (2^q) ≃ Tag q) (h : Solves (rowPicker p) V ws n)
    (y : Tag q → ℚ) (hy : ∀ z, Local (y z)) :
    ∃ c : Col a ws.length → ℚ, (∀ j, Local (c j)) ∧ ∀ z,
      (∑ j : Col a ws.length, drawBlock V (ws.get j.1) z j.2 * c j) = (2:ℚ)^n*y z := by
  obtain ⟨Y,hY,he⟩ := h (Matrix.of (fun i (_ : Fin 1) => y (p i))) (fun i _ => hy _)
  obtain ⟨c,hc,hc'⟩ := block_coefficients V ws hY
  refine ⟨c,hc,fun z => ?_⟩
  rw [←hc']
  rw [pick_mul] at he
  simpa using congrArg (fun M => M (p.symm z) 0) he

end TensorLimits.WalshDecode
