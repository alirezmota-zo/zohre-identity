import Geometry.WalshFamily
import Geometry.RowBudget

/-! Theorem 12.1. All constants are independent of the target table.
The grid can be enlarged without increasing the multiplication count. -/
namespace TensorLimits.WalshDecode
open Decode
noncomputable section

theorem first_estimate (n : ℕ) (hn : 200 ≤ n) {w K : ℤ} (hw : 0 < w) (hk : 0 < K)
    (T : Bits n → ℤ) :
    ∃ b r, ReadsAt T w K b r ∧ b ≤ constantFactor w K*2^n*(firstLog n)^3 ∧
      r ≤ 256*firstLog n*nextLog n := by
  obtain ⟨r,hr,h⟩ := row_program n 0 hn hw hk le_rfl T
  exact ⟨_,r,hr,le_rfl,by simpa only [nextLog,Nat.add_zero,pow_zero,Nat.mul_one,Nat.add_assoc]
    using h⟩

lemma row_total (C n d b r : ℕ)
    (hd : 2^d*(1+b) ≤ (1+b) + 4*C*2^n*(n.log2+9)^3)
    (hr : r ≤ 256*firstLog n*(n.log2.log2+3+2*2^d)) :
    r*(1+b) ≤ 256*firstLog n*nextLog n*(1+b) + 2048*C*2^n*(firstLog n)^4 := by
  have hs := Nat.mul_le_mul_left (512*firstLog n) hd
  apply le_trans (Nat.mul_le_mul_right (1+b) hr)
  unfold firstLog nextLog at *
  linarith only [hs]

lemma small_exact (n : ℕ) (T : Bits n → ℤ) :
    Cost T (switches n) := by
  induction n with
  | zero =>
    have h : T = (fun _ => T .nil) := by funext x;cases x;rfl
    rw [h]
    exact Cost.constant _
  | succ n ih =>
    have L := (ih (fun x => T (.cons false x))).lift_one
    have R := (ih (fun x => T (.cons true x))).lift_one
    have U := Cost.bit (0 : Fin (n+1))
    have H := (((Cost.constant 1).add (U.scalar (-1))).mul L).add (U.mul R)
    have he : switches (n+1) = 0+switches n+1+(0+switches n+1) := by
      unfold switches
      rw [pow_succ]
      have : 0 < (2:ℕ)^n := by positivity
      omega
    rw [he]
    refine (show _ = T from ?_) ▸ H
    funext x
    cases x with
    | cons b x => cases b <;> simp [tail,mask]

theorem exact_at (n b : ℕ) (w K : ℤ) (hk : 0 < K) (T : Bits n → ℤ) :
    ReadsAt T w K b (switches n) := by
  refine ⟨T,0,small_exact n T,Nat.zero_le _,fun x => ⟨grid_lift _ (Nat.zero_le b),0,?_⟩⟩
  have : (0:ℚ) < K := by exact_mod_cast hk
  simp [le_of_lt this]

theorem all_budgets (w K : ℤ) (hw : 0 < w) (hk : 0 < K) :
    ∃ A : ℕ, ∀ (n b : ℕ), 2^n ≤ b*n^2 → ∀ T : Bits n → ℤ, ∃ r,
      ReadsAt T w K b r ∧ r*(1+b) ≤ A*firstLog n*nextLog n*(1+b) +
        2048*constantFactor w K*2^n*(firstLog n)^4 := by
  let C := constantFactor w K
  obtain ⟨N,hN⟩ := eventual_hfit C
  refine ⟨256+2*2^N,?_⟩
  intro n b hb T
  by_cases hn : N ≤ n
  · obtain ⟨m,d,hm,he,hfit,hd⟩ := row_choice C n b (by unfold C constantFactor;positivity)
      (hN.1.trans hn) hb (hN.2 n hn b hb)
    subst n
    obtain ⟨r,hr,hcost⟩ := row_program m d hm hw hk hfit T
    refine ⟨r,hr,(row_total C (m+d) d b r hd hcost).trans ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))) _
  · refine ⟨switches n,exact_at n b w K hk T,?_⟩
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < nextLog n by unfold nextLog;omega))
    apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < firstLog n by unfold firstLog;omega))
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ N by omega)
    unfold switches; omega

def Reading (T : Bits n → ℤ) (w : ℤ) (K : ℝ) (b r : ℕ) :=
  ∃ (F : Bits n → ℤ) (t : ℕ), Cost F r ∧ t ≤ b ∧ ∀ x,
    let Z := (F x:ℚ) / 2^t
    (∃ z : ℤ, (2:ℚ)^b * Z = z) ∧
    ∃ k : ℤ, |(T x:ℝ) - Z - (w:ℝ)*k| ≤ 1/K

theorem real_reading {n b r : ℕ} {w : ℤ} {K : ℝ} {T : Bits n → ℤ}
    (hk : 0 < K) (h : ReadsAt T w ⌈K⌉ b r) : Reading T w K b r := by
  obtain ⟨F,t,hc,ht,he⟩ := h
  refine ⟨F,t,hc,ht,?_⟩
  intro x
  obtain ⟨hz,k,hl,hu⟩ := he x
  refine ⟨hz,k,?_⟩
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at h₁ h₂ ⊢
  exact (abs_of_nonneg h₁).le.trans (h₂.trans (one_div_le_one_div_of_le hk (Int.le_ceil _)))

/-- Theorem 12.1 with all finite quantifiers and both estimates.
The second inequality has been multiplied through by 1+b.
In fact, the integer target need not be binary. -/
theorem theorem_12_1 (w : ℤ) (K : ℝ) (hw : 2 ≤ w) (hk : 256 ≤ K) :
    ∃ A C : ℕ, 0 < C ∧
      (∀ n ≥ 200, ∀ T : Bits n → ℤ, ∃ b r, Reading T w K b r ∧
        b ≤ C*2^n*(firstLog n)^3 ∧ r ≤ 256*firstLog n*nextLog n) ∧
      (∀ n b : ℕ, 2^n ≤ b*n^2 → ∀ T : Bits n → ℤ, ∃ r, Reading T w K b r ∧
        r*(1+b) ≤ A*firstLog n*nextLog n*(1+b) + 2048*C*2^n*(firstLog n)^4) := by
  have hw' : 0 < w := by omega
  have hk' : 0 < K := by linarith
  have hp : 0 < ⌈K⌉ := Int.ceil_pos.mpr hk'
  obtain ⟨A,hA⟩ := all_budgets w ⌈K⌉ hw' hp
  refine ⟨A,constantFactor w ⌈K⌉,by unfold constantFactor;positivity,?_,?_⟩
  · intro n hn T
    obtain ⟨b,r,h,hb,hr⟩ := first_estimate n hn hw' hp T
    exact ⟨b,r,real_reading hk' h,hb,hr⟩
  · intro n b hb T
    obtain ⟨r,h,hr⟩ := hA n b hb T
    exact ⟨r,real_reading hk' h,hr⟩

end
end TensorLimits.WalshDecode
