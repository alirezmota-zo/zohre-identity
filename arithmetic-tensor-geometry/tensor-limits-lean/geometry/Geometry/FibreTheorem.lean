import Geometry.FibreUniform
import Geometry.FibreScale
import Geometry.CommonTables

/-! # The simultaneous random-table statement of Theorem 8.4 -/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Tails Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def SharpBoolean (T : Input n → Bool) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 →
    scale n (η^2*2^n) ≤ 28*leastCost T η ∧
    ∃ s : ℕ, CircuitAt T η s ∧ ((max 1 s : ℕ):ℝ) ≤ 10000000*scale n (η^2*2^n)

theorem fibre_upper (hn : 128 ≤ n.log2) (T : Input n → Bool)
    (hl : ∀ d ≤ n.log2, LitOK d (n.log2/8) T)
    (hm : ∀ d, n.log2 ≤ d → d ≤ n → MajOK d T)
    (η : ℝ) (hp : 0 < η) (he : η ≤ 1/2) :
    ∃ s : ℕ, CircuitAt T η s ∧ ((max 1 s : ℕ):ℝ) ≤ 10000000*scale n (η^2*2^n) := by
  have hb : η^2 * 2^n ≤ 2^n := by
    simpa using mul_le_mul_of_nonneg_right (show η^2 ≤ 1 by nlinarith)
      (by positivity : (0:ℝ) ≤ 2^n)
  rcases fibre_scale n hn (η^2*2^n) (by positivity) hb with
    ⟨d,hd,h₁,h₂⟩ | ⟨d,hd,hl',h₁,h₂⟩ | h
  · obtain ⟨s,hs,hc⟩ := hl d hd η hp he h₁
    exact ⟨s,hc,le_trans (by exact_mod_cast hs) h₂⟩
  · obtain ⟨s,hs,hc⟩ := hm d hl' hd η hp he h₁
    refine ⟨s,hc,?_⟩
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (d:ℝ)+1)
    exact le_trans (by exact_mod_cast hs) h₂
  · obtain ⟨s,C,hC,hS,hT,hs⟩ := exact_boolean n T
    refine ⟨s,⟨C,hC,hS,?_⟩,?_⟩
    · rw [hT,show hits T T = 2^n by simp [hits,Input]]
      push_cast
      simpa using mul_le_mul_of_nonneg_right (show 1/2+η ≤ 1 by linarith)
        (by positivity : (0:ℝ) ≤ 2^n)
    · apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)+1)
      exact le_trans (by exact_mod_cast hs) h

theorem SharpBoolean.window {T : Input n → Bool} (ht : SharpBoolean T)
    (η : ℝ) (hp : 0 < η) (he : η ≤ 1/2) :
    scale n (η^2*2^n) ≤ 28*leastCost T η ∧
    (leastCost T η : ℝ) ≤ 10000000*scale n (η^2*2^n) := by
  obtain ⟨h,s,⟨C,hC,_,ha⟩,hs⟩ := ht η hp he
  refine ⟨h,le_trans ?_ hs⟩
  exact_mod_cast (show leastCost T η ≤ max 1 s from
    (leastCost_spec T he).2 ⟨by omega,s,le_max_right _ _,C,hC,ha⟩)

theorem theorem_8_4_random (n : ℕ) (hn : 128 ≤ n.log2) :
    ∃ B : Finset (Input n → Bool), B.card*(n.log2+1) ≤ 2^(2^n) ∧
      ∀ T ∉ B, SharpBoolean T := by
  obtain ⟨B,hB,hT⟩ := all_fibres n hn
  refine ⟨B,hB,?_⟩
  intro T ht η hp he
  obtain ⟨hl,hm,h⟩ := hT T ht
  exact ⟨h η hp he,fibre_upper hn T hl hm η hp he⟩

end
end TensorLimits.BooleanPrediction
