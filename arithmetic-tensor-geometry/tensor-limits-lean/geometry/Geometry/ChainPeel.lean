import Geometry.ChainBase

/-! # Dyadic leading terms of the common squaring chain -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {q g H t A : ℕ}

namespace Peel

lemma zero : Peel g H t A 0 0 := ⟨0, by simp⟩

lemma add {v a w b : ℤ} (h : Peel g H t A v a) (k : Peel g H t A w b) :
    Peel g H t A (v+w) (a+b) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  refine ⟨r+s,?_⟩
  rw [mul_add,hr,hs]
  ring

lemma sum {ι : Type*} (s : Finset ι) {v a : ι → ℤ} (h : ∀ i ∈ s, Peel g H t A (v i) (a i)) :
    Peel g H t A (∑ i ∈ s, v i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (g:=g) (H:=H) (t:=t) (A:=A))
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma mul {u B : ℕ} {v a w b : ℤ} (h : Peel g H t A v a) (k : Peel g H u B w b) :
    Peel g H (t+u) (A+B) (v*w) (a*b) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  refine ⟨a*s+r*b+2^H*r*s,?_⟩
  rw [Nat.mul_add,Nat.mul_add,pow_add,pow_add,mul_mul_mul_comm (2^(H*A):ℤ) _ v w,hr,hs]
  ring

lemma discard {v a : ℤ} (h : Peel g H t A v a) {r B : ℕ}
    (hle : g*r + H*A + H ≤ g*t + H*B) : Peel g H r B v 0 := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨2^d*(a+2^H*c),?_⟩
  apply mul_left_cancel₀ (show (2:ℤ)^(H*A) ≠ 0 by positivity)
  calc
    _ = (2:ℤ)^(H*B)*(2^(H*A)*v) := by ring
    _ = (2:ℤ)^(g*t + H*B)*(a+2^H*c) := by rw [hc,pow_add]; ring
    _ = _ := by rw [hd,pow_add,pow_add,pow_add]; ring

lemma extract {v a : ℤ} (h : Peel g H t A v a) (hle : H*A ≤ g*t) :
    ∃ r : ℤ, v = 2^(g*t-H*A)*(a+2^H*r) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  apply mul_left_cancel₀ (show (2:ℤ)^(H*A) ≠ 0 by positivity)
  rw [hr,←mul_assoc,←pow_add,Nat.add_sub_of_le hle]

end Peel

lemma injectE_diff (g H : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) (s : ℕ) (z : Tag q) :
    diff z (injectE g H U v s) =
      ∑ i, (2:ℤ)^(g*U i-H*s) * v s i * (if z i = true ∧ wt z = 1 then 1 else 0) := by
  unfold injectE
  rw [diff_sum _ _ (fun i x => (2:ℤ)^(g*U i-H*s)*v s i*(if x i then 1 else 0))]
  apply sum_congr rfl
  intro i _
  rw [diff_mul,diff_coordinate z (fun _ => 1),diff_one,diff_one]
  by_cases hi : z i = true
  · simp [hi,erase_wt z i hi]
  · simp [hi]

lemma injectE_single (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) (s : ℕ) (hU : ∀ i, H*s ≤ g*U i)
    (z : Tag q) (hz : wt z = 1) :
    Peel g H (grade U z) s (diff z (injectE g H U v s)) (mult (v s) z) := by
  obtain ⟨i,hi⟩ : ∃ i, z i = true := by
    by_contra! h
    simp [wt,bval,h] at hz
  have hs : wt (shift z i) = 0 := by have := erase_wt z i hi; omega
  have hf (j : Fin q) : shift z i j = false := by
    have hj : bval (shift z i j) ≤ wt (shift z i) :=
      single_le_sum (f:=fun l => bval (shift z i l)) (fun _ _ => Nat.zero_le _) (mem_univ j)
    cases he : shift z i j <;> simp [he,hs,bval] at *
  refine ⟨0,?_⟩
  rw [injectE_diff,Finset.sum_eq_single i]
  · rw [erase_grade U z i hi,erase_mult _ z i hi]
    simp only [hi,hz,grade,mult,hf,if_true,and_self,Bool.false_eq_true,if_false,
      sum_const_zero,prod_const_one,mul_one,add_zero,mul_zero]
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (hU i)]
  · intro j _ hji
    have hj : z j = false := by simpa [shift,hji] using hf j
    simp [hj]
  · simp

lemma injectE_other (g H : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) (s : ℕ)
    (z : Tag q) (hz : wt z ≠ 1) : diff z (injectE g H U v s) = 0 := by
  simp [injectE_diff,hz]

end TensorLimits.WalshDecode
