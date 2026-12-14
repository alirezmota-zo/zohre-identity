import Geometry.FibreUnion
import Geometry.FibreRate
import Geometry.FibreLiteral
import Geometry.FibreMajority

/-! # Simultaneous good events for both Boolean predictors -/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Tails Finset
open scoped Classical
noncomputable section

lemma all_literal (n : ℕ) (hn : 128 ≤ n.log2) :
    ∃ B : Finset (Input n → Bool), B.card*n ≤ 16*4^(n.log2/8)*(n.log2+1)*2^(2^n) ∧
      ∀ T ∉ B, ∀ d ≤ n.log2, LitOK d (n.log2/8) T := by
  rw [mul_right_comm _ (n.log2+1)]
  apply finite_union_scaled
  intro d hd
  obtain ⟨h₁,h₂,h₃⟩ := fibre_range n d hn hd
  have he : d+(n-d) = n := by omega
  have hv : ∃ B : Finset (Input n → Bool), B.card*(n-d) ≤ 8*4^(n.log2/8)*2^(2^n) ∧
      ∀ T ∉ B, LitOK d (n.log2/8) T := by
    have hh := literal_level d (n-d) (n.log2/8) h₂ (by omega) h₃
    rw [he] at hh
    exact hh
  obtain ⟨B,hB,hT⟩ := hv
  refine ⟨B,(Nat.mul_le_mul_left _ h₁).trans ?_,hT⟩
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 2 hB).trans_eq (by ring)

lemma all_majority (n : ℕ) (hn : 128 ≤ n.log2) :
    ∃ B : Finset (Input n → Bool), B.card*n ≤ 4096*2^(2^n) ∧
      ∀ T ∉ B, ∀ d, n.log2 ≤ d → d ≤ n → MajOK d T := by
  have h₀ := fibre_rate n hn
  rw [Nat.add_mul] at h₀
  have he : n.log2+(n-n.log2) = n := by omega
  have ha : ∀ d, n.log2 ≤ d → d ≤ n.log2+(n-n.log2) →
      ∃ B : Finset (Input n → Bool), B.card*2^d ≤ 1024*2^(2^n) ∧ ∀ T ∉ B, MajOK d T := by
    intro d _ hd
    have hh := majority_level d (n-d)
    rw [show d+(n-d) = n by omega] at hh
    exact hh
  obtain ⟨B,hB,hT⟩ := finite_union_geometric _ _ _ _ ha
  rw [he] at hT
  refine ⟨B,?_,hT⟩
  have h := Nat.mul_le_mul_left B.card (Nat.lt_log2_self (n:=n)).le
  rw [pow_succ,←mul_assoc] at h
  omega

theorem all_fibres (n : ℕ) (hn : 128 ≤ n.log2) :
    ∃ B : Finset (Input n → Bool), B.card*(n.log2+1) ≤ 2^(2^n) ∧
      ∀ T ∉ B, (∀ d ≤ n.log2, LitOK d (n.log2/8) T) ∧
        (∀ d, n.log2 ≤ d → d ≤ n → MajOK d T) ∧
        (∀ η : ℝ, 0 < η → η ≤ 1/2 → scale n (η^2*2^n) ≤ 28*leastCost T η) := by
  have hr := fibre_rate n hn
  have hn' : 2 ≤ n := by rw [Nat.add_mul] at hr; omega
  obtain ⟨B,hB,hT⟩ := all_literal n hn
  obtain ⟨C,hC,hU⟩ := all_majority n hn
  obtain ⟨D,hD,hV⟩ := least_cost_lower n hn'
  refine ⟨B ∪ C ∪ D,?_,?_⟩
  · have hs : (B ∪ C ∪ D).card*n ≤ (16*4^(n.log2/8)*(n.log2+1)+4097)*2^(2^n) := by
      have hu := (card_union_le (B ∪ C) D).trans (Nat.add_le_add_right (card_union_le B C) _)
      apply le_trans (Nat.mul_le_mul_right n hu)
      rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
      rw [Nat.mul_succ] at hD
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    rw [mul_right_comm]
    apply (Nat.mul_le_mul_right _ hs).trans
    rw [mul_comm _ (2^(2^n)),mul_assoc]
    exact Nat.mul_le_mul_left _ hr
  · intro T h
    simp only [mem_union,not_or] at h
    exact ⟨hT T h.1.1,hU T h.1.2,hV T h.2⟩

end
end TensorLimits.BooleanPrediction
