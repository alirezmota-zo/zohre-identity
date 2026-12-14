import Geometry.FibreScore
import Geometry.FibreCount
import Geometry.SignTail

/-! # Signed coordinate predictors

At least half the fibres supply a coordinate with large positive score.
On all other fibres the choice of sign gives a nonnegative contribution.
-/

namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Tails Finset
open scoped Classical
noncomputable section

private def useful (j k : ℕ) : Finset (Input j → Bool) :=
  univ.filter (fun T => ∃ i : Fin j,
    Real.sqrt (k*(2:ℝ)^j) ≤ 16 * score (fun x => x i) T)

private lemma coordinate_orthogonal (j : ℕ) (i k : Fin j) (hi : i ≠ k) :
    score (fun x : Input j => x i) (fun x => x k) = 0 := by
  let flip := fun x : Input j => Function.update x i (! x i)
  have inv : Function.Involutive flip := fun x => by simp [flip, Function.update_idem]
  let f := fun x : Input j => if x k = x i then (1:ℝ) else -1
  have he := Equiv.sum_comp (inv.toPerm flip) f
  have hu (x : Input j) : f (flip x) = -f x := by
    unfold f flip
    simp only [Function.update_self,Function.update_of_ne (Ne.symm hi)]
    cases x k <;> cases x i <;> norm_num
  change (∑ x, f (flip x)) = ∑ x, f x at he
  simp only [hu,Finset.sum_neg_distrib] at he
  change (∑ x, f x) = 0
  linarith

private theorem useful_card (j k : ℕ) (hk : 16 ≤ k) (hf : k ≤ 2^j) :
    (2^(2^j) - (useful j k).card) * j ≤ 2^(2^j) * 4 * 4^k := by
  let P := fun T : Input j → Bool => ∃ i : Fin j,
    Real.sqrt (k*(2:ℝ)^j) ≤ 16 * score (fun x => x i) T
  have h : 2^(2^j) - (useful j k).card = (univ.filter (fun T => ¬ P T)).card := by
    have he := card_filter_add_card_filter_not (s:=univ) P
    rw [card_univ] at he
    have hc : Fintype.card (Input j → Bool) = 2^(2^j) := by simp [Input]
    rw [hc] at he
    change 2^(2^j) - (univ.filter P).card = _
    omega
  rw [h]
  have hc : Fintype.card (Input j) = 2^j := by simp [Input]
  have hh := sign_tail (fun i : Fin j => fun x : Input j => x i) (coordinate_orthogonal j)
    k hk (by rwa [hc])
  rw [Fintype.card_fin] at hh
  simp only [hc,Nat.cast_pow,Nat.cast_ofNat] at hh
  rw [← Nat.cast_le (α:=ℝ)]
  push_cast
  exact hh

private lemma useful_many (d j k : ℕ) (hk : 16 ≤ k) (hf : k ≤ 2^j) :
    (sparse (useful j k) (Input d) 2).card*j ≤ 8*4^k*2^(2^(d+j)) := by
  have h := sparse_half (useful j k) (Input d)
  have hc : Fintype.card (Input j → Bool) = 2^(2^j) := by simp [Input]
  have hd : Fintype.card (Input d) = 2^d := by simp [Input]
  rw [hc,hd,←pow_mul,←pow_add,add_comm j d] at h
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(2^j) by positivity)
  have he := Nat.mul_le_mul_right j h
  have hg := Nat.mul_le_mul_right (2^(2^(d+j))) (useful_card j k hk hf)
  linarith only [he,hg]

private lemma useful_literal (j k : ℕ) (hj : 0 < j) (T : Input j → Bool) :
    ∃ l : Fin j × Bool, 0 ≤ score (literal l) T ∧
      (T ∈ useful j k → Real.sqrt (k*(2:ℝ)^j) ≤ 16 * score (literal l) T) := by
  by_cases h : T ∈ useful j k
  · obtain ⟨i,hi⟩ := (mem_filter.mp h).2
    have hv := Real.sqrt_nonneg (k*(2:ℝ)^j)
    exact ⟨(i,false), show 0 ≤ score (fun x => x i) T by linarith,fun _ => hi⟩
  · obtain ⟨b,hb⟩ := score_orient (fun x => x ⟨0,hj⟩) T
    exact ⟨(⟨0,hj⟩,b),(abs_nonneg _).trans hb.ge,fun he => (h he).elim⟩

private lemma dense_compl {α β : Type} [Fintype α] [Fintype β]
    (G : Finset α) (U : β → α) (hU : U ∉ sparse G β 2) :
    ∃ A : Finset β, Fintype.card β ≤ 2 * A.card ∧ ∀ i ∈ A, U i ∈ G := by
  refine ⟨univ.filter fun i => U i ∈ G, ?_,fun i hi => (mem_filter.mp hi).2⟩
  exact le_of_not_gt (fun h => hU (mem_filter.mpr ⟨mem_univ _,h⟩))

private theorem useful_score (d j k : ℕ) (hj : 0 < j) (T : Input (d+j) → Bool)
    (hT : fibreTable d j T ∉ sparse (useful j k) (Input d) 2) :
    ∃ f : Input d → Fin j × Bool,
      (2:ℝ)^d * Real.sqrt (k*(2:ℝ)^j) ≤ 32 *
        score (fun x => literal (f («prefix» x)) (suffix x)) T := by
  let Y := fibreTable d j T
  obtain ⟨I,hn,hi⟩ := dense_compl _ Y hT
  have hI : (2:ℝ)^d ≤ 2 * I.card := by
    rw [show Fintype.card (Input d) = 2^d by simp [Input]] at hn
    exact_mod_cast hn
  choose f hf h using (fun u => useful_literal j k hj (Y u))
  refine ⟨f,?_⟩
  rw [score_global T (fun u => literal (f u))]
  have hsum := sum_le_sum (s:=I) (fun i hI => h i (hi i hI))
  rw [sum_const,nsmul_eq_mul,←Finset.mul_sum] at hsum
  have hsub := sum_le_sum_of_subset_of_nonneg (f:=fun u => score (literal (f u)) (Y u))
    (subset_univ I) (fun i _ _ => hf i)
  have ht := mul_le_mul_of_nonneg_right hI (Real.sqrt_nonneg (k*(2:ℝ)^j))
  unfold Y at *
  linarith only [hsum, hsub, ht]

theorem literal_level (d j k : ℕ) (hj : 0 < j) (hk : 16 ≤ k) (hf : k ≤ 2^j) :
    ∃ bad : Finset (Input (d+j) → Bool), bad.card * j ≤ 8 * 4^k * 2^(2^(d+j)) ∧
      ∀ T ∉ bad, ∀ η : ℝ, 0 < η → η ≤ 1/2 → 4096 * (η^2*2^(d+j)) ≤ (2:ℝ)^d * k →
      ∃ s, max 1 s ≤ 8*2^d ∧ ∃ C : Code (d+j) s, Legal C ∧ Standard C ∧
        ((1/2 + η)*2^(d+j) ≤ (Tails.hits (eval C) T : ℝ)) := by
  refine ⟨(sparse (useful j k) (Input d) 2).map (fibreTable d j).symm.toEmbedding,?_,?_⟩
  · rw [card_map]
    exact useful_many d j k hk hf
  intro T hT η _ _ h
  rw [mem_map_equiv,Equiv.symm_symm] at hT
  obtain ⟨f,hs⟩ := useful_score d j k hj T hT
  obtain ⟨s,hs',C,hC,hS,he⟩ := literal_code d j f
  refine ⟨s,hs',C,hC,hS,?_⟩
  have hl : 64 * η * 2^(d+j) ≤ (2:ℝ)^d * Real.sqrt (k*(2:ℝ)^j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow ((2:ℝ)^d),Real.sq_sqrt (by positivity)]
    have ht := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2^(d+j) by positivity)
    rw [pow_add] at ht ⊢
    linarith only [ht]
  rw [←he, score_eq,show Fintype.card (Input (d+j)) = 2^(d+j) by simp [Input]] at hs
  push_cast at hs
  linarith only [hl,hs]

end
end TensorLimits.BooleanPrediction
