import Geometry.FibreScore
import Geometry.FibreCount
import Geometry.FibreVote

/-! # Majority predictors on dyadic fibres

One table of constants on the addresses gives agreement at every
advantage below the common threshold for that address length.
-/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Tails Finset Real
open scoped Classical
noncomputable section

private def strongVotes (j : ℕ) :=
  univ.filter (fun U : Input j → Bool => (Fintype.card (Input j):ℝ) ≤
    4 * (score (fun _ => false) U)^2)

private lemma strong_count (j : ℕ) :
    Fintype.card (Input j → Bool) ≤ 16 * (strongVotes j).card := by
  have h : (Fintype.card (Input j → Bool):ℝ) ≤ 16 * (strongVotes j).card := by
    rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact many_majorities (fun _ => false)
  exact_mod_cast h

private lemma sparse_compl {α β : Type} [Fintype α] [Fintype β]
    (G : Finset α) (U : β → α) (hU : U ∉ sparse G β 32) :
    ∃ A : Finset β, Fintype.card β ≤ 32 * A.card ∧ ∀ i ∈ A, U i ∈ G := by
  refine ⟨univ.filter fun i => U i ∈ G, ?_,fun i hi => (mem_filter.mp hi).2⟩
  exact le_of_not_gt (fun h => hU (mem_filter.mpr ⟨mem_univ _,h⟩))

private lemma strong_total {d j : ℕ} (U : Input d → Input j → Bool)
    (hU : U ∉ sparse (strongVotes j) (Input d) 32) :
    (2:ℝ)^d * √((2:ℝ)^j) ≤ 64 * ∑ i, |score (fun _ => false) (U i)| := by
  obtain ⟨A,h,hA⟩ := sparse_compl _ _ hU
  have ha : (2:ℝ)^d ≤ 32 * (A.card:ℝ) := by
    rw [show Fintype.card (Input d) = 2^d by simp [Input]] at h
    exact_mod_cast h
  have hs : (A.card:ℝ)*√((2:ℝ)^j) ≤ 2 * ∑ i, |score (fun _ => false) (U i)| := by
    rw [←nsmul_eq_mul,←sum_const,Finset.mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun _ _ _ => mul_nonneg (by norm_num) (abs_nonneg _)))
    refine sum_le_sum (fun i hi => Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (abs_nonneg _),?_⟩)
    rw [mul_pow,sq_abs,show (2:ℝ)^2 = 4 by norm_num]
    have hh : (Fintype.card (Input j):ℝ) ≤ 4 * (score (fun _ => false) (U i))^2 :=
      (mem_filter.mp (hA i hi)).2
    simpa [Input] using hh
  linarith only [hs,mul_le_mul_of_nonneg_right ha (sqrt_nonneg ((2:ℝ)^j))]

private lemma vote_threshold (d j : ℕ) {η : ℝ}
    (h : 16384 * (η^2*2^(d+j)) ≤ (2:ℝ)^d) :
    128 * (η*2^(d+j)) ≤ (2:ℝ)^d * √((2:ℝ)^j) := by
  have h' : 128 * (η * 2^j) ≤ √((2:ℝ)^j) := by
    apply Real.le_sqrt_of_sq_le
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^d by positivity)
    rw [pow_add] at h
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^j by positivity)]
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ (2:ℝ)^d by positivity)]

private lemma orient_constants {d j : ℕ} (T : Input (d+j) → Bool) :
    ∃ f : Input d → Bool,
      score (fun x => f («prefix» x)) T =
        ∑ i, |score (fun _ => false) (fibreTable d j T i)| := by
  choose b hb using fun i => score_orient (fun _ => false) (fibreTable d j T i)
  let f := fun i => if b i then !false else false
  refine ⟨f,?_⟩
  have h := score_global T (fun i _ => f i)
  exact h.trans (sum_congr rfl (fun i _ => hb i))

theorem majority_level (d j : ℕ) :
    ∃ bad : Finset (Input (d+j) → Bool), bad.card * 2^d ≤ 1024 * 2^(2^(d+j)) ∧
    ∀ T ∉ bad, ∀ η : ℝ, 0 < η → η ≤ 1/2 → 16384 * (η^2*2^(d+j)) ≤ (2:ℝ)^d →
      ∃ s, max 1 s * (d+1) ≤ 32*2^d ∧ ∃ C : Code (d+j) s, Legal C ∧ Standard C ∧
        ((1/2 + η)*2^(d+j) ≤ (Tails.hits (eval C) T : ℝ)) := by
  let B := sparse (strongVotes j) (Input d) 32
  refine ⟨B.map (fibreTable d j).symm.toEmbedding,?_,?_⟩
  · rw [card_map]
    have hs := sparse_small (strongVotes j) (Input d) (strong_count j)
    rw [show Fintype.card (Input d) = 2^d by simp [Input],
      show Fintype.card (Input j → Bool) = 2^(2^j) by simp [Input],←pow_mul,
      Nat.mul_comm (2^j) (2^d),←pow_add] at hs
    exact hs
  · intro T hT η _ _ hη
    have hB : fibreTable d j T ∉ B :=
      fun h => hT (mem_map.mpr ⟨_,h,(fibreTable d j).symm_apply_apply T⟩)
    obtain ⟨f,hf⟩ := orient_constants T
    obtain ⟨s,hs,C,hC,hS,hc⟩ := prefix_code d j f
    refine ⟨s,hs,C,hC,hS,?_⟩
    have ht := (vote_threshold d j hη).trans (strong_total _ hB)
    rw [←hf,←hc,score_eq,show Fintype.card (Input (d+j)) = 2^(d+j) by simp [Input],
      Nat.cast_pow,Nat.cast_ofNat] at ht
    linarith only [ht]

end
end TensorLimits.BooleanPrediction
