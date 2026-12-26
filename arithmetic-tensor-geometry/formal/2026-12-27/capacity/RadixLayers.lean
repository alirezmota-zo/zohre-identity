import RadixStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The full recursion, including unmarked addresses and arbitrary gaps. -/
namespace Descending
open Finset
variable {I S Z : Type} [Fintype S]

theorem gap_bound {B : ℤ} (hb : 1 ≤ B) {marked : ℕ → Prop} {m L : ℕ}
    {D : S → Z → ℤ} (hD : Bounded B marked m D)
    (hs : (Fintype.card S : ℤ) ≤ B^L)
    (hg : ∀ u < m, marked u → u + L < m) (x : I → S → Z) (i : I) :
    0 ≤ rowSum x D i ∧ rowSum x D i ≤ B^m := by
  have bound := hD (m-L) (fun u hu h => by have := hg u hu h; omega)
  refine ⟨sum_nonneg (fun s _ => (bound s _).1), ?_⟩
  by_cases h : L ≤ m
  · calc
      _ ≤ ∑ _s : S, B^(m-L) := sum_le_sum (fun s _ => (bound s _).2.le)
      _ = (Fintype.card S : ℤ)*B^(m-L) := by simp
      _ ≤ B^L*B^(m-L) := mul_le_mul_of_nonneg_right hs (pow_nonneg (by omega) _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le h]
  · have hz (s : S) : D s (x i s) = 0 := by
      have hp := bound s (x i s)
      rw [Nat.sub_eq_zero_of_le (by omega : m ≤ L), pow_zero] at hp
      omega
    unfold rowSum
    rw [sum_eq_zero (fun s _ => hz s)]
    exact pow_nonneg (by omega) _

/-- A mark at k represents address R−1−k. Occupied unmarked rows
have zero targets. Their spacing hypothesis is empty when all are marked. -/
def Admissible (x : I → S → Z) (k : I → ℕ) (marked : ℕ → Prop) (B : ℤ)
    (T : I → ℤ) : Prop :=
  (∀ m, marked m → Independent x (fun i => k i = m)) ∧
    (∀ i, ¬ marked (k i) → T i = 0 ∧
      ∃ L : ℕ, (Fintype.card S : ℤ) ≤ B^L ∧ ∀ u < k i, marked u → u + L < k i)

theorem interpolate (x : I → S → Z) (k : I → ℕ) (marked : ℕ → Prop) (T : I → ℤ)
    (f : ℕ) {w : ℤ} (hw : 0 < w) (h : Admissible x k marked (2^f) T) (r : ℕ) :
    let B := (2 : ℤ)^f
    ∃ D : S → Z → ℤ, Bounded B marked r D ∧
      ∀ i, k i < r → Fits B w (k i) (T i) (rowSum x D i) := by
  intro B
  have hb : 1 ≤ B := by have hh : 0 < B := by unfold B; positivity
                        omega
  induction r with
  | zero =>
    refine ⟨fun _ _ => 0, ?_, fun i hi => by omega⟩
    exact fun m _ _ _ => ⟨le_rfl, pow_pos (by omega) _⟩
  | succ m ih =>
    obtain ⟨D,hD,hfit⟩ := ih
    by_cases hm : marked m
    · obtain ⟨c,hc,hs⟩ := solve_digit (h.1 m hm) f m T D hw
      refine ⟨fun s z => D s z + B^m*c s z, add_digit hb hm hD hc, ?_⟩
      intro i hi
      by_cases he : k i = m
      · rw [he]
        exact hs i he
      · rw [update_sum]
        exact preserve (hfit i (by omega)) (by omega) _
    · refine ⟨D,fun r hr => hD r (fun u hu => hr u (by omega)), ?_⟩
      intro i hi
      by_cases he : k i = m
      · obtain ⟨ht,L,hl,hg⟩ := h.2 i (he.symm ▸ hm)
        rw [he] at hg
        obtain ⟨hlo,hhi⟩ := gap_bound hb hD hl hg x i
        refine ⟨0,?_⟩
        rw [ht, he, mul_zero, zero_add, mul_zero, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg hw.le hlo)]
        exact mul_le_mul_of_nonneg_left hhi hw.le
      · exact hfit i (by omega)

#print axioms gap_bound
#print axioms interpolate
end Descending
