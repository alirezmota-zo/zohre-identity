import Geometry.CommonTables

/-! Complete recovery on the integral boundary of Theorem 10.1. -/
noncomputable section
namespace TensorLimits.Prediction
open TensorLimits.Shapes TensorLimits.Records TensorLimits.Depth
open TensorLimits.GraphCount TensorLimits.Rounding
open Finset
open scoped Classical
variable {n s b r : ℕ} {T : Input n → Bool} {K : ℚ}

theorem parity_succeeds (b : ℕ) (hk : 0 < K) (h : T ∈ classAt n s r) :
    succeeds T s b r (1/2) 2 K := by
  have hs := positive_size h
  rw [classAt,dif_pos hs] at h
  obtain ⟨C,hC⟩ := h
  unfold outputs at hC
  split at hC
  · rename_i hl
    obtain ⟨x,hr,hout⟩ := hC
    choose f hf z hz hp using hout
    refine ⟨hs,C,hl,x,f,hr,hf,?_,?_⟩
    · intro a
      exact ⟨2^b*z a,by rw [hz a];push_cast;rfl⟩
    have hall (a : Input n) : Reads (f a (graph C hs).root) (T a) 2 K := by
      refine ⟨z a / 2,?_⟩
      have he : (if T a then (1:ℤ) else 0) + 2*(z a / 2) = z a := by
        rw [← hp a]; omega
      rw [hz a,he,sub_self]
      exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩
    simp [numMatches,hall,Input]
    norm_num
  · exact False.elim hC

theorem full_hits (Z : Input n → ℚ) (w : ℤ) (K : ℚ)
    (h : (1/2+(1/2:ℝ))*2^n ≤ (numMatches T Z w K:ℝ)) :
    ∀ a, Reads (Z a) (T a) w K := by
  have hcard : Fintype.card (Input n) ≤ numMatches T Z w K := by
    rw [show Fintype.card (Input n) = 2^n by simp [Input]]
    norm_num at h
    exact_mod_cast h
  have he := eq_of_subset_of_card_le (filter_subset (fun a => Reads (Z a) (T a) w K) univ)
    (by rw [card_univ];exact hcard)
  intro a
  exact (mem_filter.mp (he.symm ▸ mem_univ a :
    a ∈ univ.filter (fun i => Reads (Z i) (T i) w K))).2

theorem effective_zero {w : ℤ} (he : min b r = 0) (hw : w%2 = 0)
    (hk : 2 < K) (h : succeeds T s b r (1/2) w K) : T ∈ classAt n s r := by
  obtain ⟨hs,C,hl,x,f,hr,hc,hg,ha⟩ := h
  have hall := full_hits _ _ _ ha
  have hlst : T ∈ listed C hs b r := by
    rw [listed,dif_pos hl]
    exact ⟨x,hr,fun a => ⟨f a,hc a,hg a,(extends_reading hw hk (hall a)).symm⟩⟩
  have hh := effective C hs b r hlst
  rw [he,listed,dif_pos hl] at hh
  obtain ⟨x',hr',hf⟩ := hh
  rw [classAt,dif_pos hs]
  refine ⟨C,?_⟩
  rw [outputs,dif_pos hl]
  refine ⟨x',hr',?_⟩
  intro a
  obtain ⟨g,hc',⟨z,hz⟩,heq⟩ := hf a
  rw [pow_zero,one_mul] at hz
  refine ⟨g,hc',z,hz,?_⟩
  have hp : (1/2:ℚ).floor = 0 := by
    have hlo : 0 ≤ (1/2:ℚ).floor := by rw [Rat.le_floor_iff]; norm_num
    have hhi : (1/2:ℚ).floor < 1 := by rw [Rat.floor_lt_iff]; norm_num
    omega
  rw [heq,extension_val,hz,roundedParity,add_comm,round_shift,hp]
  norm_num

theorem zero_iff (he : min b r = 0) (hk : 2 < K) :
    succeeds T s b r (1/2) 2 K ↔ T ∈ classAt n s r :=
  ⟨effective_zero he (by decide) hk,parity_succeeds b (by linarith)⟩

theorem integral_endpoint (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Set (Input n → Bool), bad.ncard ≤ 2^(3*(2^n)/4) ∧
      ∀ (T : Input n → Bool) (b r : ℕ) (K : ℚ), min b r = 0 → 2 < K → ∃ s : ℕ,
        IsLeast {m | succeeds T m b r (1/2) 2 K} s ∧
        s * Seeds.tradeoff n r ≤ 121 * 2^n ∧
        (T ∉ bad → 2^n ≤ 3600*s*Seeds.tradeoff n r) := by
  obtain ⟨bad,hb,h⟩ := theorem_9_5 n hn
  refine ⟨bad,hb,?_⟩
  intro T b r K he hk
  simp only [zero_iff he hk]
  exact h T r

end TensorLimits.Prediction
