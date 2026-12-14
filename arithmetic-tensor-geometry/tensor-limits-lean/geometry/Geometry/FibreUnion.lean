import Geometry.FibreCode

/-! # Simultaneous Boolean prediction across all dyadic address lengths -/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Tails Finset
open scoped Classical
noncomputable section

def CircuitAt {n : ℕ} (T : Input n → Bool) (η : ℝ) (s : ℕ) :=
  ∃ C : Code n s, Legal C ∧ Standard C ∧ ((1/2 + η)*2^n ≤ (hits (eval C) T : ℝ))

def LitOK {n : ℕ} (d k : ℕ) (T : Input n → Bool) :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → 4096 * (η^2*2^n) ≤ (2:ℝ)^d * k →
    ∃ s, max 1 s ≤ 8*2^d ∧ CircuitAt T η s

def MajOK {n : ℕ} (d : ℕ) (T : Input n → Bool) :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → 16384 * (η^2*2^n) ≤ (2:ℝ)^d →
    ∃ s, max 1 s * (d+1) ≤ 32*2^d ∧ CircuitAt T η s

lemma finite_union_scaled {α : Type} (l M n : ℕ) (P : ℕ → α → Prop)
    (h : ∀ d ≤ l, ∃ B : Finset α, B.card*n ≤ M ∧ ∀ T ∉ B, P d T) :
    ∃ B : Finset α, B.card*n ≤ M*(l+1) ∧ ∀ T ∉ B, ∀ d ≤ l, P d T := by
  induction l with
  | zero =>
    obtain ⟨B,hB,hT⟩ := h 0 le_rfl
    refine ⟨B,by simpa using hB,fun T ht d hd => ?_⟩
    rw [show d = 0 by omega]
    exact hT T ht
  | succ l ih =>
    obtain ⟨B,hB,hT⟩ := ih (fun d hd => h d (by omega))
    obtain ⟨C,hC,hU⟩ := h (l+1) le_rfl
    refine ⟨B ∪ C,?_,?_⟩
    · apply le_trans (Nat.mul_le_mul_right n (card_union_le B C))
      rw [Nat.add_mul,Nat.mul_succ M (l+1)]
      exact Nat.add_le_add hB hC
    · intro T ht d hd
      by_cases he : d = l+1
      · subst d
        exact hU T (fun hu => ht (mem_union_right _ hu))
      · exact hT T (fun hu => ht (mem_union_left _ hu)) d (by omega)


lemma finite_union_geometric {α : Type} (l t M : ℕ) (P : ℕ → α → Prop)
    (h : ∀ d, l ≤ d → d ≤ l+t → ∃ B : Finset α, B.card*2^d ≤ M ∧ ∀ T ∉ B, P d T) :
    ∃ B : Finset α, B.card*2^l ≤ 2*M ∧ ∀ T ∉ B, ∀ d, l ≤ d → d ≤ l+t → P d T := by
  induction t generalizing l with
  | zero =>
    obtain ⟨B,hB,hT⟩ := h l le_rfl le_rfl
    refine ⟨B,by omega,fun T ht d hd he => ?_⟩
    rw [show d = l by omega]
    exact hT T ht
  | succ t ih =>
    obtain ⟨B,hB,hT⟩ := ih (l+1) (fun d hd he => h d (by omega) (by omega))
    obtain ⟨C,hC,hU⟩ := h l le_rfl (by omega)
    refine ⟨B ∪ C,?_,?_⟩
    · apply le_trans (Nat.mul_le_mul_right _ (card_union_le B C))
      rw [Nat.add_mul]
      rw [pow_succ, ←Nat.mul_assoc] at hB
      omega
    · intro T ht d hd he
      by_cases hdl : d = l
      · subst d
        exact hU T (fun hu => ht (mem_union_right _ hu))
      · exact hT T (fun hu => ht (mem_union_left _ hu)) d (by omega) (by omega)

end
end TensorLimits.BooleanPrediction
