import Geometry.BooleanLower
import Geometry.CompleteScale
import Geometry.RegisterCompiler

/-! One set of targets for the Boolean, parity and rounded models.
The exceptional proportion is at most 3/(n+1). -/
noncomputable section
namespace TensorLimits.CommonTables
open TensorLimits.Shapes TensorLimits.Prediction
open Finset
open scoped Classical

variable {n : ℕ}
abbrev Table (n : ℕ) := Input n → Bool

def Hard (T : Table n) : Prop :=
  (∀ (s : ℕ) (η : ℝ), 0 < η → η ≤ 1/2 → BooleanPrediction.succeeds T s η →
    BooleanPrediction.scale n (η^2 * 2^n) ≤ 28*s) ∧
  (∀ r, ∃ s : ℕ, IsLeast {m | T ∈ classAt n m r} s ∧
    s * Seeds.tradeoff n r ≤ 121 * 2^n ∧ 2^n ≤ 3600*s*Seeds.tradeoff n r) ∧
  (∀ (s b r : ℕ) (η : ℝ) (w : ℤ) (K : ℚ), 0 < η → η ≤ 1/2 →
    w%2 = 0 → 2 < K → succeeds T s b r η w K →
    scaleJ n (min b r) r (η^2 * 2^n) ≤ 640*s)

lemma tail (n : ℕ) (hn : 4 ≤ n) :
    (2:ℕ)^(3*(2^n)/4) * (n+1) ≤ 2^(2^n) := by
  have h : n^2 ≤ 2^n := by exact_mod_cast quad_le_exp n hn
  have he : 4*n ≤ 2^n := by nlinarith
  apply le_trans (Nat.mul_le_mul_left _ (show n+1 ≤ 2^n from Nat.lt_two_pow_self))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem almost_all (n : ℕ) (hn : 4 ≤ n) :
    ∃ bad : Finset (Table n), bad.card * (n+1) ≤ 3*2^(2^n) ∧
      ∀ T ∉ bad, Hard T := by
  obtain ⟨A,ha,hA⟩ := BooleanPrediction.theorem_8_4_lower n (by omega)
  obtain ⟨B,hb,hB⟩ := theorem_9_5 n (by omega)
  obtain ⟨C,hc,hC⟩ := theorem_10_1_lower n (by omega)
  refine ⟨A ∪ B.toFinset ∪ C,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card'] at hb
    have h := (Nat.mul_le_mul_right (n+1) hb).trans (tail n hn)
    apply le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))
    simp only [Nat.add_mul]
    omega
  intro T ht
  simp only [mem_union,Set.mem_toFinset,not_or] at ht
  refine ⟨hA T ht.1.1,?_,hC T ht.2⟩
  intro r
  obtain ⟨s,hs,hu,hl⟩ := hB T r
  exact ⟨s,hs,hu,hl ht.1.2⟩

theorem exists_common (n : ℕ) (hn : 4 ≤ n) : ∃ T : Table n, Hard T := by
  obtain ⟨B,hb,h⟩ := almost_all n hn
  by_contra! ht
  have he : B = univ := eq_univ_of_forall fun T => by
    by_contra he
    exact ht T (h T he)
  have hc : B.card = 2^(2^n) := by simp [he,Table,Input]
  rw [hc,mul_comm (3:ℕ)] at hb
  have := Nat.le_of_mul_le_mul_left hb (by positivity)
  omega

/-- Existence only. The choice of T carries no computational bound. -/
theorem common_family : ∃ F : ∀ n, Table n, ∀ n ≥ 4, Hard (F n) := by
  refine ⟨fun n => if h : 4 ≤ n then Classical.choose (exists_common n h) else fun _ => false,?_⟩
  intro n hn
  simp only [dif_pos (show 4 ≤ n from hn)]
  exact Classical.choose_spec (exists_common n hn)

theorem Hard.exact {T : Table n} (h : Hard T) (hn : 4 ≤ n) (s b r : ℕ)
    (w : ℤ) (K : ℚ) (hw : w%2 = 0) (hk : 2 < K)
    (hs : succeeds T s b r (1/2) w K) : completeScale n (min b r) r ≤ 2560*s := by
  have hu := h.2.2 s b r (1/2) w K (by norm_num) le_rfl hw hk hs
  exact (exact_cost n _ _ hn).trans (by linarith)

end TensorLimits.CommonTables
