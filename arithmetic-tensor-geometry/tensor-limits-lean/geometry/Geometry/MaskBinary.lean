import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary packing on a projected row set

For a mask with error small enough to allow several base-w layers,
clear the common grid denominator before extracting the binary digits.
The threshold only depends on the two radices and their lengths.
-/
namespace TensorLimits.MaskBinary
open Finset

variable {X I : Type} {n : ℕ}

def pack (w : ℤ) (f : Fin n → ℤ) : ℤ := ∑ i, w^i.val * f i

theorem pack_succ (w : ℤ) (f : Fin (n+1) → ℤ) :
    pack w f = f 0 + w * pack w (fun i : Fin n => f i.succ) := by
  rw [pack,Fin.sum_univ_succ,pack,mul_sum]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ',mul_assoc]

theorem pack_linear (w A : ℤ) (f g : Fin n → ℤ) :
    pack w (fun j => A * f j + g j) = A * pack w f + pack w g := by
  simp only [pack,mul_add,sum_add_distrib,mul_sum,mul_left_comm _ A]

/-- A base-w layer may have arbitrarily large representatives. It is
enough that the residue vector of one layer determines its label. -/
theorem radix (w : ℤ) (hw : 0 < w) (f : X → I → ℤ)
    (step : ∀ u v, (∀ i, w ∣ f u i - f v i) → u = v)
    (x y : Fin n → X)
    (hc : ∀ i, w^n ∣ pack w (fun j => f (x j) i) - pack w (fun j => f (y j) i)) :
    x = y := by
  induction n with
  | zero => exact funext fun j => Fin.elim0 j
  | succ n ih =>
    simp only [pow_succ',pack_succ] at hc
    have h0 : x 0 = y 0 := by
      apply step
      intro i
      have h := dvd_trans (dvd_mul_right w (w^n)) (hc i)
      rw [add_sub_add_comm,← mul_sub] at h
      exact (dvd_add_left (dvd_mul_right w _)).mp h
    have hs : (fun i : Fin n => x i.succ) = fun i : Fin n => y i.succ := by
      apply ih
      intro i
      have h := hc i
      rw [h0,add_sub_add_left_eq_sub,← mul_sub] at h
      obtain ⟨l,hl⟩ := h
      exact ⟨l,mul_left_cancel₀ hw.ne' (by rw [hl,mul_assoc])⟩
    funext j
    refine Fin.cases h0 ?_ j
    exact fun k => congrFun hs k

theorem small {w u v : ℤ} (hd : w ∣ u - v) (h1 : |u - v| < w) : u = v := by
  have h := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) h1 ((dvd_abs _ _).mpr hd)
  exact sub_eq_zero.mp (abs_eq_zero.mp h)

/-- Bounds for a word of binary digits with no shifts. -/
theorem bits (f : Fin n → ℤ) (h : ∀ j, f j = 0 ∨ f j = 1) :
    0 ≤ pack 2 f ∧ pack 2 f < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have := ih (fun j => f j.succ) (fun j => h j.succ)
    rw [pack_succ,pow_succ']
    rcases h 0 with h0 | h0 <;> omega

theorem binary {w : ℕ} (hw : 2^n ≤ w) (b g : X → I → ℤ)
    (hb : ∀ x i, b x i = 0 ∨ b x i = 1) (hi : Function.Injective b)
    (x y : Fin n → X)
    (hc : ∀ i, (w : ℤ) ∣ pack 2 (fun j => b (x j) i + w*g (x j) i) -
      pack 2 (fun j => b (y j) i + w*g (y j) i)) : x = y := by
  refine radix 2 (by decide) b ?_ x y ?_
  · intro u v h
    apply hi
    funext i
    apply small (h i)
    rcases hb u i with hu|hu <;> rcases hb v i with hv|hv <;>
      rw [hu,hv] <;> decide
  · intro i
    have aux (t : Fin n → X) :
        pack 2 (fun j => b (t j) i + w*g (t j) i) =
         (w : ℤ) * pack 2 (fun j => g (t j) i) + pack 2 (fun j => b (t j) i) := by
      simpa only [add_comm] using pack_linear 2 (w : ℤ)
        (fun j => g (t j) i) (fun j => b (t j) i)
    have h := hc i
    rw [aux x,aux y,add_sub_add_comm,← mul_sub] at h
    have hd := (dvd_add_right (dvd_mul_right (w : ℤ) _)).mp h
    have hx := bits (fun j => b (x j) i) (fun j => hb (x j) i)
    have hy := bits (fun j => b (y j) i) (fun j => hb (y j) i)
    have hw' : (2:ℤ)^n ≤ w := by exact_mod_cast hw
    rw [small hd (abs_lt.mpr (by omega)),sub_self]
    exact dvd_zero _

theorem pack_bound {w C Q : ℤ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (f : Fin n → ℤ) (he : ∀ j, C * |f j| ≤ Q) :
    C * |pack w f| ≤ (∑ j : Fin n, w^j.val) * Q := by
  unfold pack
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hC)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (pow_nonneg hw _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he j) (pow_nonneg hw _)

theorem geom_binary (h : ℕ) : (∑ j : Fin h, (2:ℤ)^j.val) = 2^h - 1 := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,pow_succ]
    ring

theorem geom_w {w : ℤ} (hw : 2 ≤ w) (a : ℕ) :
    (∑ j : Fin a, w^j.val) ≤ 2 * w^(a-1) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.succ_sub_one]
    have hb : (∑ j : Fin n, w^j.val) ≤ w^n := by
      cases n with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one] at ih
        rw [pow_succ']
        exact ih.trans (mul_le_mul_of_nonneg_right hw (pow_nonneg (by omega) _))
    omega

theorem error {Q w h a : ℕ} (hQ : 0 < Q) (hw : 2 ≤ w)
    (f : Fin a → Fin h → ℤ)
    (he : ∀ t j, 4*((w^(a-1)*2^h:ℕ):ℤ)*|f t j| ≤ (Q:ℤ)) :
    2 * |pack (w:ℤ) (fun t => pack 2 (f t))| < (Q:ℤ) := by
  let C : ℤ := (w:ℤ)^(a-1) * 2^h
  have hw' : 2 ≤ (w:ℤ) := by omega
  have hC : 0 < C := by unfold C; positivity
  have hb := pack_bound (by omega : 0 ≤ (w:ℤ)) (by positivity : 0 ≤ 4*C)
    (fun t => pack 2 (f t))
    (fun t => pack_bound (by decide : (0:ℤ) ≤ 2) (by positivity : 0 ≤ 4*C) (f t)
      (fun j => by simpa only [C,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he t j))
  rw [geom_binary] at hb
  have hh : 0 ≤ (2:ℤ)^h - 1 := by
    rw [← geom_binary]
    exact sum_nonneg fun i _ => by positivity
  have hu := hb.trans (mul_le_mul_of_nonneg_right (geom_w hw' a)
    (mul_nonneg hh (by positivity)))
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*C)
  rw [← mul_assoc,show 2*C*2=4*C by ring]
  apply lt_of_le_of_lt hu
  unfold C
  have : 0 < (w:ℤ)^(a-1) * (Q:ℤ) := by positivity
  linarith only [this]

/-- Mixed-radix packing for the modular case of Theorem 7.1.
The error bound permits equality at the threshold. -/
theorem inject {Q w h a : ℕ} (hQ : 0 < Q) (hw : 2^h ≤ w) (hw' : 2 ≤ w)
    (b : X → I → ℤ) (v g e : X → I → ℤ)
    (hb : ∀ x i, b x i = 0 ∨ b x i = 1) (hi : Function.Injective b)
    (he : ∀ x i, 4*((w^(a-1)*2^h:ℕ):ℤ)*|e x i| ≤ (Q:ℤ))
    (hv : ∀ x i, v x i = (Q:ℤ)*(b x i + w*g x i) + e x i)
    (x y : Fin a → Fin h → X)
    (hc : ∀ i, (↑(Q*w^a) : ℤ) ∣
        (∑ t : Fin a, (w:ℤ)^t.val * ∑ j : Fin h, (2:ℤ)^j.val * v (x t j) i) -
         ∑ t : Fin a, (w:ℤ)^t.val * ∑ j : Fin h, (2:ℤ)^j.val * v (y t j) i) :
    x = y := by
  let F := fun (u : Fin h → X) (i : I) => pack 2 (fun j => b (u j) i + w*g (u j) i)
  apply radix (w:ℤ) (by omega) F (binary hw b g hb hi) x y
  intro i
  let P := fun (t : Fin a → Fin h → X) => pack (w:ℤ) (fun l => F (t l) i)
  let E := fun (t : Fin a → Fin h → X) =>
    pack (w:ℤ) (fun l => pack 2 (fun j => e (t l j) i))
  have hh (t : Fin a → Fin h → X) :
      pack (w:ℤ) (fun l => pack 2 (fun j => v (t l j) i)) = (Q:ℤ) * P t + E t := by
    simp only [hv,pack_linear,F,P,E]
  have hc' : (↑(Q*w^a) : ℤ) ∣
      pack (w:ℤ) (fun l => pack 2 (fun j => v (x l j) i)) -
      pack (w:ℤ) (fun l => pack 2 (fun j => v (y l j) i)) := hc i
  rw [Nat.cast_mul,Nat.cast_pow,hh x,hh y,add_sub_add_comm,← mul_sub] at hc'
  have hd := dvd_trans (dvd_mul_right (Q:ℤ) ((w:ℤ)^a)) hc'
  have he' : (Q:ℤ) ∣ E x - E y := (dvd_add_right (dvd_mul_right _ _)).mp hd
  have bound (t : Fin a → Fin h → X) : 2 * |E t| < (Q : ℤ) :=
    error hQ hw' (fun l j => e (t l j) i) (fun l j => he (t l j) i)
  have hxy : E x = E y := by
    apply small he'
    apply lt_of_le_of_lt (abs_sub _ _)
    have := bound x
    have := bound y
    omega
  rw [hxy,sub_self,add_zero] at hc'
  obtain ⟨t,ht⟩ := hc'
  refine ⟨t,?_⟩
  apply mul_left_cancel₀ (by omega : (Q:ℤ) ≠ 0)
  rw [mul_assoc] at ht
  exact ht

end TensorLimits.MaskBinary
