import Ordinary

/-! The high-digit checksum. For a fixed checksum, equality of any one
digit forces equality of the entire vector. The alphabet may have size one. -/
namespace Twelve
open Finset
variable {Q m : ℕ}

theorem radix_top (d : Fin Q) (hd : d.val + 1 = Q) (m : ℕ) :
    radix (fun _ : Fin m => d) + 1 = Q^m := by
  induction m with
  | zero => simp [radix]
  | succ m ih =>
    rw [radix_step, pow_succ', ← ih, Nat.mul_succ]
    omega

theorem digit_change (d : Fin Q) (hd : 0 < d.val) (ht : d.val+1 < Q)
    (x y : Fin m → Fin Q) (c : ℕ) (hc : c ≤ 1)
    (he : radix x + radix (fun _ : Fin m => d) + c = radix y) :
    ∀ i, x i ≠ y i := by
  induction m generalizing c with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    rw [radix_step, radix_step, radix_step] at he
    let a := (x 0).val + d.val + c
    have ha : a < 2*Q := by unfold a; omega
    let q := if a < Q then 0 else 1
    have hq : q ≤ 1 := by unfold q; split <;> omega
    have ho : a = (y 0).val + Q*q := by
      have hi : a % Q = (y 0).val := by
        let b := radix (fun i : Fin m => x i.succ) + radix (fun _ : Fin m => d)
        have he' : a + Q*b = (y 0).val + Q * radix (fun i : Fin m => y i.succ) := by
          unfold a b
          rw [Nat.mul_add]
          omega
        simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (y 0).isLt]
          using congrArg (fun z => z % Q) he'
      have hj : a / Q = q := by
        apply Nat.div_eq_of_lt_le
        · unfold q; split <;> simp; omega
        · unfold q; split <;> simp <;> omega
      rw [← hi, ← hj, Nat.mod_add_div]
    have hx : x 0 ≠ y 0 := by
      intro e
      unfold a q at ho
      split at ho <;> simp [e] at ho <;> omega
    have htail : radix (fun i : Fin m => x i.succ) + radix (fun _ : Fin m => d) + q =
        radix (fun i : Fin m => y i.succ) := by
      apply Nat.mul_left_cancel (show 0 < Q by omega)
      rw [Nat.mul_add, Nat.mul_add]
      unfold a at ho
      omega
    intro i
    exact Fin.cases hx (ih _ _ q hq htail) i

theorem digit_change_zero (d : Fin Q) (hd : 0 < d.val) (x y : Fin m → Fin Q)
    (he : radix x + radix (fun _ : Fin m => d) = radix y) :
    ∀ i, x i ≠ y i := by
  by_cases ht : d.val + 1 < Q
  · exact digit_change d hd ht x y 0 (by decide) he
  have hmax := radix_top d (by omega) m
  have hy := radix_lt y
  have hx : radix x = 0 := by omega
  rw [hx,zero_add] at he
  let z : Fin Q := ⟨0, by omega⟩
  have h₁ : x = fun _ => z := radix_injective (by simpa [radix,z] using hx)
  have h₂ : (fun _ => d) = y := radix_injective he
  intro i
  rw [h₁,← h₂]
  exact fun e => (Nat.ne_of_lt hd) (congrArg Fin.val e)

def checksum (x : Fin (m+1) → Fin Q) : ℕ :=
  radix (fun j : Fin m => x j.succ) + radix (fun _ : Fin m => x 0)

theorem checksum_lt (x : Fin (m+1) → Fin Q) : checksum x < 2 * Q^m := by
  unfold checksum
  have h := radix_lt (fun j : Fin m => x j.succ)
  have t := radix_lt (fun _ : Fin m => x 0)
  omega

theorem checksum_change (x y : Fin (m+1) → Fin Q)
    (he : checksum x = checksum y) (h0 : (y 0).val < (x 0).val) :
    ∀ i, x i ≠ y i := by
  let d : Fin Q := ⟨(x 0).val - (y 0).val, by omega⟩
  have hd : 0 < d.val := by dsimp [d]; omega
  have h₀ : x 0 ≠ y 0 := by exact fun e => (Nat.ne_of_lt h0) (congrArg Fin.val e.symm)
  have h₁ : radix (fun _ : Fin m => x 0) =
      radix (fun _ : Fin m => d) + radix (fun _ : Fin m => y 0) := by
    unfold radix
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← Nat.mul_add, show d.val + (y 0).val = (x 0).val by dsimp [d]; omega]
  unfold checksum at he
  rw [h₁, ← Nat.add_assoc] at he
  intro i
  exact Fin.cases h₀ (digit_change_zero d hd _ _ (Nat.add_right_cancel he)) i

theorem checksum_recover (x y : Fin (m+1) → Fin Q)
    (he : checksum x = checksum y) (i : Fin (m+1)) (hi : x i = y i) : x = y := by
  obtain h | h | h := lt_trichotomy (x 0).val (y 0).val
  · exact ((checksum_change y x he.symm h) i hi.symm).elim
  · have h0 := Fin.ext h
    unfold checksum at he
    rw [h0] at he
    have ht := radix_injective (Nat.add_right_cancel he)
    funext j
    exact Fin.cases h0 (fun k => congrFun ht k) j
  · exact ((checksum_change x y he h) i hi).elim

#print axioms radix_top
#print axioms digit_change
#print axioms digit_change_zero
#print axioms checksum_lt
#print axioms checksum_change
#print axioms checksum_recover
end Twelve
