import Geometry.WalshDecodeSystem

/-! # Finite differences of powers of a weighted affine form -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {n d g : ℕ}

def shift (x : Tag n) (i : Fin n) : Tag n := Function.update x i false

def diff : {n : ℕ} → Tag n → (Tag n → ℤ) → ℤ
  | 0, _, f => f Fin.elim0
  | _+1, x, f =>
    if x 0 then diff (fun i => x i.succ) (fun y => f (Fin.cons true y) - f (Fin.cons false y))
    else diff (fun i => x i.succ) (fun y => f (Fin.cons false y))

lemma diff_add (x : Tag n) (f h : Tag n → ℤ) :
    diff x (fun y => f y+h y) = diff x f + diff x h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [diff]
    split
    · rw [←ih]
      congr 1
      ext
      ring
    · exact ih _ _ _

lemma diff_mul (x : Tag n) (f : Tag n → ℤ) (k : ℤ) :
    diff x (fun y => k*f y) = k*diff x f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [diff]
    split
    · simp_rw [←mul_sub]
      exact ih _ _
    · exact ih _ _

lemma diff_zero (x : Tag n) : diff x (fun _ => 0) = 0 := by
  simpa using diff_mul x (fun _ => 0) 0

lemma diff_sum {ι : Type} (x : Tag n) (s : Finset ι) (f : ι → Tag n → ℤ) :
    diff x (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, diff x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [diff_zero]
  | insert i s h ih =>
    simp only [sum_insert h]
    rw [diff_add,ih]

lemma diff_coordinate (x : Tag n) (f : Tag n → ℤ) (i : Fin n) :
    diff x (fun y => if y i then f y else 0) =
      if x i then diff x f + diff (shift x i) f else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [diff,Fin.cons_zero,if_true,Bool.false_eq_true,if_false,sub_zero]
      have he : (fun i : Fin n => shift x 0 i.succ) = (fun i => x i.succ) := by
        ext j; simp [shift]
      rw [he,show shift x 0 0 = false by simp [shift]]
      split
      · simp only [Bool.false_eq_true,if_false]
        rw [←diff_add]
        simp
      · exact diff_zero _
    | succ i =>
      have he : (fun j : Fin n => shift x i.succ j.succ) = shift (fun j => x j.succ) i := by
        ext j
        by_cases h : j = i <;> simp [h,shift,Function.update_apply]
      simp only [diff,he,show shift x i.succ 0 = x 0 by simp [shift,Ne.symm (Fin.succ_ne_zero i)],Fin.cons_succ]
      split
      · simp_rw [show ∀ (p : Prop) [Decidable p] (a b : ℤ), (if p then a else 0)-(if p then b else 0)=(if p then a-b else 0) by intros; split <;> simp]
        exact ih (fun j => x j.succ) (fun y => f (Fin.cons true y)-f (Fin.cons false y)) i
      · exact ih (fun j => x j.succ) (fun y => f (Fin.cons false y)) i

def grade (u : Fin n → ℕ) (x : Tag n) := ∑ i, if x i then u i else 0
def mult (v : Fin n → ℤ) (x : Tag n) := ∏ i, if x i then v i else 1

lemma erase_grade (u : Fin n → ℕ) (x : Tag n) (i : Fin n) (hi : x i=true) :
    grade u x = u i + grade u (shift x i) := by
  unfold grade
  rw [←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ (fun j => if shift x i j then u j else 0) (mem_univ i)]
  simp only [hi,if_true,show shift x i i=false by simp [shift],Bool.false_eq_true,if_false,zero_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [shift,(mem_erase.mp hj).1]

lemma erase_wt (x : Tag n) (i : Fin n) (hi : x i=true) :
    wt x = wt (shift x i) + 1 := by
  exact (erase_grade (fun _ => 1) x i hi).trans (Nat.add_comm ..)

lemma erase_mult (v : Fin n → ℤ) (x : Tag n) (i : Fin n) (hi : x i=true) :
    mult v x = v i * mult v (shift x i) := by
  unfold mult
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ (fun j => if shift x i j then v j else 1) (mem_univ i)]
  simp only [hi,if_true,show shift x i i=false by simp [shift],Bool.false_eq_true,if_false,one_mul]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [shift,(mem_erase.mp hj).1]

def affine (g : ℕ) (u : Fin n → ℕ) (v : Fin n → ℤ) (x : Tag n) : ℤ :=
  1 + ∑ i, (2:ℤ)^(g*u i) * v i * (if x i then 1 else 0)

lemma diff_affine (g : ℕ) (u : Fin n → ℕ) (v : Fin n → ℤ) (x : Tag n) (f : Tag n → ℤ) :
    diff x (fun y => affine g u v y * f y) =
      diff x f + ∑ i, (2:ℤ)^(g*u i) * v i *
        (if x i then diff x f + diff (shift x i) f else 0) := by
  simp only [affine,add_mul,one_mul,sum_mul,mul_assoc,ite_mul,zero_mul]
  rw [diff_add, diff_sum _ _ (fun i y => (2:ℤ)^(g*u i) * (v i * (if y i then f y else 0)))]
  simp_rw [diff_mul,diff_coordinate]


lemma diff_one (x : Tag n) : diff x (fun _ => 1) = if wt x=0 then 1 else 0 := by
  induction n with
  | zero => simp [diff,wt]
  | succ n ih =>
    have h : wt x = bval (x 0)+wt (fun i => x i.succ) := Fin.sum_univ_succ _
    rw [diff,h]
    cases x 0 <;> simp [ih,bval,diff_zero]

lemma ff_step (d k : ℕ) : ((d+1).descFactorial k:ℤ) =
    (d.descFactorial k:ℤ) + k * (d.descFactorial (k-1):ℤ) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_descFactorial_succ,Nat.descFactorial_succ,Nat.succ_sub_one]
    by_cases h : k ≤ d
    · push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_of_lt (by omega : d < k)]; simp

def Stripped (g t : ℕ) (v a : ℤ) := ∃ r : ℤ, v = 2^(g*t)*(a+2^g*r)

lemma Stripped.add {t : ℕ} {v a w b : ℤ} (h : Stripped g t v a) (k : Stripped g t w b) :
    Stripped g t (v+w) (a+b) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := k
  exact ⟨r+s,by ring⟩

lemma Stripped.mul {t s : ℕ} {v a w b : ℤ} (h : Stripped g t v a) (k : Stripped g s w b) :
    Stripped g (t+s) (v*w) (a*b) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨u,rfl⟩ := k
  refine ⟨a*u+r*b+2^g*r*u,?_⟩
  rw [Nat.mul_add,pow_add]
  ring

lemma Stripped.sum {t : ℕ} (s : Finset (Fin n)) (v a : Fin n → ℤ)
    (h : ∀ i, Stripped g t (v i) (a i)) :
    Stripped g t (∑ i ∈ s, v i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add ih

lemma strip_coordinate {u : Fin n → ℕ} (hu : ∀ i, 0 < u i) (v : Fin n → ℤ)
    (f : Tag n → ℤ) (d : ℕ)
    (h : ∀ x, Stripped g (grade u x) (diff x f) (d.descFactorial (wt x)*mult v x))
    (x : Tag n) (i : Fin n) :
    Stripped g (grade u x)
      (2^(g*u i)*v i*(if x i then diff x f + diff (shift x i) f else 0))
      ((bval (x i):ℤ) * (d.descFactorial (wt x-1)*mult v x)) := by
  by_cases hi : x i=true
  · obtain ⟨r,hr⟩ := h x
    obtain ⟨s,hs⟩ := h (shift x i)
    let m := d.descFactorial (wt x)*mult v x + (2:ℤ)^g*r
    refine ⟨2^(g*(u i-1))*v i*m+s*v i,?_⟩
    rw [if_pos hi,hr,hs]
    unfold m
    rw [erase_grade u x i hi,erase_wt x i hi,erase_mult v x i hi,Nat.succ_sub_one,
      Nat.mul_add,pow_add]
    have he : (2:ℤ)^(g*u i) = 2^g * 2^(g*(u i-1)) := by
      have := hu i
      rw [←pow_add,show g+g*(u i-1)=g*u i by simpa [Nat.mul_add] using congrArg (fun m => g*m) (show 1+(u i-1)=u i by omega)]
    simp only [hi,bval,if_true,Nat.cast_one]
    rw [he]
    ring
  · exact ⟨0,by simp [bval,hi]⟩

lemma power_rows {u : Fin n → ℕ} (hu : ∀ i, 0 < u i) (v : Fin n → ℤ) (d : ℕ)
    (x : Tag n) : Stripped g (grade u x) (diff x (fun y => affine g u v y ^ d))
      (d.descFactorial (wt x)*mult v x) := by
  induction d generalizing x with
  | zero =>
    refine ⟨0,?_⟩
    simp only [pow_zero,diff_one,mul_zero,add_zero]
    by_cases h : wt x=0
    · have hz (i : Fin n) : x i = false := by
        have ht : bval (x i) ≤ wt x := single_le_sum (f:=fun j => bval (x j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
        cases he : x i <;> simp [he,h,bval] at * 
      simp [h,grade,mult,hz]
    · simp [h,Nat.descFactorial_of_lt (show 0 < wt x by omega)]
  | succ d ih =>
    simp_rw [pow_succ']
    rw [diff_affine]
    have hf := (ih x).add (Stripped.sum univ _ _ (strip_coordinate hu v _ d ih x))
    rw [←Finset.sum_mul,←Nat.cast_sum] at hf
    rw [ff_step,add_mul,mul_assoc]
    exact hf

end TensorLimits.WalshDecode
