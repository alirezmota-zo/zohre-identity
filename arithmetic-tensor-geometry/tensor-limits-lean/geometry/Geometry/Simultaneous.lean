import Geometry.Profiles
import TensorLimits.Seeds

/-! Finite exceptional sets for all cancellation depths at once.
A nested family on a finite alphabet attains the union of any nonempty
subfamily. This avoids the loss of a factor D from grouping depths. -/
namespace TensorLimits.Trade
open Finset TensorLimits.Products
open scoped Classical
noncomputable section

theorem nested {A : Type} [Fintype A] (U : ℕ → Set A) (h : Monotone U)
    (p : ℕ → Prop) (B : ℕ) (hb : ∀ j, p j → (U j).ncard ≤ B) :
    {a | ∃ j, p j ∧ a ∈ U j}.ncard ≤ B := by
  let T := {a | ∃ j, p j ∧ a ∈ U j}
  have ht : ∀ a : T, ∃ j, p j ∧ a.val ∈ U j := fun a => a.property
  choose f hf hg using ht
  by_cases hn : Nonempty T
  · obtain ⟨b,_,hmax⟩ := exists_max_image univ f univ_nonempty
    apply le_trans _ (hb _ (hf b))
    exact Set.ncard_le_ncard (show T ⊆ U (f b) from fun a ha =>
      h (hmax ⟨a,ha⟩ (mem_univ _)) (hg ⟨a,ha⟩))
  · have he : T = ∅ := Set.eq_empty_of_forall_notMem (fun a h => hn ⟨⟨a,h⟩⟩)
    change T.ncard ≤ B
    simp [he]

def price (n s r : ℕ) := s * (n + min s (2+r).log2)

def exceptional {A : Type} (U : ℕ → ℕ → Set A) (n : ℕ) : Set A :=
  {a | ∃ s ∈ range (2^n+1), ∃ r, 1200 * price n s r ≤ 2^n ∧ a ∈ U s r}

theorem exceptional_card {A : Type} [Fintype A] (U : ℕ → ℕ → Set A) (n : ℕ)
    (h : ∀ s, Monotone (U s))
    (hb : ∀ s r, s ≤ 2^n → (U s r).ncard ≤ 2^(600*price n s r)) :
    (exceptional U n).ncard ≤ (2^n+1) * 2^(2^n/2) := by
  let F (s : ℕ) := {a | ∃ r, 1200 * price n s r ≤ 2^n ∧ a ∈ U s r}
  rw [← card_range (2^n+1)] -- only the outer count changes
  apply union_bound _ _ F
  intro s hs
  apply nested _ (h s)
  intro r hr
  exact (hb s r (by have := mem_range.mp hs; omega)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))


lemma short_price {n r s : ℕ} (hn : 2 ≤ n)
    (h : 3600*s*Seeds.tradeoff n r < 2^n) :
    s ≤ 2^n ∧ 1200*price n s r ≤ 2^n := by
  have ht : 1 ≤ Seeds.tradeoff n r := by
    apply le_min (Nat.one_le_pow _ _ (by decide))
    omega
  have hs := Nat.mul_le_mul_left (3600*s) ht
  refine ⟨by omega,?_⟩
  unfold price
  unfold Seeds.tradeoff at h
  rcases le_total (n+(2+r).log2) (2^(n/2)) with h1|h1
  · rw [min_eq_right h1] at h
    have hm := Nat.mul_le_mul_left s (Nat.add_le_add_left (min_le_right s (2+r).log2) n)
    rw [mul_assoc] at h
    omega
  · rw [min_eq_left h1] at h
    have hx : 2^n ≤ 2^(n/2)*2^(n/2)*2 := by
      rw [← pow_add,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hl : s ≤ 2^(n/2) := by
      by_contra! hlt
      have hm := Nat.mul_le_mul_right (2^(n/2)) hlt.le
      rw [mul_assoc] at h
      omega
    have ha : n ≤ 2*2^(n/2) := by
      have hm : n/2 < 2^(n/2) := Nat.lt_two_pow_self
      omega
    have hm := Nat.mul_le_mul_left s (show n + min s (2+r).log2 ≤ 3*2^(n/2) by omega)
    nlinarith

lemma exponential_exception {n : ℕ} (hn : 5 ≤ n) :
    (2^n+1)*2^(2^n/2) ≤ 2^(3*(2^n)/4) := by
  have hb : 4*(n+1) ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  calc
    _ ≤ 2^(n+1) * 2^(2^n/2) := Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end
end TensorLimits.Trade
