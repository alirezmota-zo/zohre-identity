import Geometry.Product
import Geometry.Charge
import TensorLimits.Records

/-! Converting the local expansion polynomial to a single weighted
family of parity words for a fixed valuation record. -/
namespace TensorLimits.GraphCount
noncomputable section
open TensorLimits.Signatures TensorLimits.Weights TensorLimits.Records
open TensorLimits.Depth TensorLimits.Products TensorLimits.Charge
open Finset Real
open scoped Classical

variable {X A E I : Type} [Fintype I] {d S : ℕ} {g : Graph (Fin d) E I}

lemma change_weight {W V : (I → ℕ) → ℕ → Prop} {z : X → I → ℚ} {a b : ℕ}
    {p : X → ℚ} (h : Weighted W (allIndices I) z a p)
    (hh : ∀ e, W e a → V e b) : Weighted V (allIndices I) z b p := by
  induction h with
  | term he => exact Weighted.term (hh _ he)
  | add _ _ ip iq => exact ip.add iq
  | smul c _ ip => exact ip.smul c

theorem of_poly {K : I → ℕ} {w : I → ℕ} {D : ℕ} (hK : ∀ i, 0 < K i)
    (hD : 0 < D) (hw : ∀ i, w i * K i = D)
    (p : Poly I) (z : X → I → ℚ) :
    Weighted (scaled (fun i => (K i:ℝ)) D) (allIndices I) z
      (p.wdeg w) (fun x => p.eval (z x)) := by
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  have hr := scaled_rules (K:=fun i => (K i:ℝ)) hp
  induction p with
  | c q => exact constant hr _ q
  | v i =>
    apply change_weight (linear (K:=fun j => (K j:ℝ)) i)
    intro e he
    refine le_trans he ?_
    have hi : 0 < (K i:ℝ) := by exact_mod_cast hK i
    rw [div_le_div_iff₀ hi hp, Nat.cast_one, one_mul]
    exact_mod_cast (hw i).symm.le
  | add p q ip iq =>
    exact Weighted.add (ip.mono hr (le_max_left _ _)) (iq.mono hr (le_max_right _ _))
  | mul p q ip iq => exact ip.mul hr iq

def size (P : Profile g) (i : I) := (P.t (g.leaf i)).toNat + 1

theorem size_bound (hg : Function.Injective g.leaf) (P : Profile g)
    (hs : ∑ v, bits (P.t v) ≤ S) :
    ∏ i, size P i ≤ 2^S := by
  calc
    _ ≤ ∏ i, 2^(bits (P.t (g.leaf i))) := Finset.prod_le_prod' fun _ _ => bits_bound _
    _ = 2^(∑ i, bits (P.t (g.leaf i))) := by rw [← Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply le_trans _ hs
      have ht : ∑ i, bits (P.t (g.leaf i)) = ∑ j ∈ (univ.image g.leaf), bits (P.t j) := (Finset.sum_image (f:=fun j => bits (P.t j)) (g:=g.leaf) hg.injOn).symm
      rw [ht]
      exact Finset.sum_le_sum_of_subset (subset_univ _)

theorem weighted_record (P : Profile g) (Ts : List (Tree E I))
    (ht : ∀ s ∈ Ts, Good g g.root s) (u : Tree E I → ℚ) (z : X → I → ℚ) :
    Weighted (allowed (fun i => (size P i:ℝ))) (allIndices I) z 1
      (fun x => (compile P Ts u).eval (z x)) := by
  let D := ∏ i, size P i
  let w := fun i => D / size P i
  have hk i : 0 < size P i := Nat.succ_pos _
  have hd : 0 < D := Finset.prod_pos fun i _ => hk i
  have hw i : w i * size P i = D :=
    Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))
  have ha := of_poly hk hd hw (compile P Ts u) z
  have hb := compile_wdeg P Ts ht u w D (fun i => (hw i).le)
  exact degree_one (by exact_mod_cast hd) ha (by exact_mod_cast hb)


theorem one_record [Fintype A] (hg : Function.Injective g.leaf) (P : Profile g)
    (hs : ∑ v, bits (P.t v) ≤ S)
    (Ts : List (Tree E I)) (ht : ∀ s ∈ Ts, Good g g.root s)
    (u : A → Tree E I → ℚ) (hu : ∀ a s, Local (u a s))
    (Q : X → Profile g) (hr : ∀ x, SameRecord P (Q x))
    (z : X → I → ℚ) (hz : ∀ x i, Local (z x i))
    (F : X → A → Bool)
    (hf : ∀ x a, Parity (Records.eval (Q x) Ts (u a) (z x)) (if F x a then 1 else 0)) :
    (Set.range F).ncard ≤ 2^(8*Fintype.card I+2*S) := by
  by_cases hh : 1 ≤ (Set.range F).ncard
  · let K := fun i => (size P i : ℝ)
    have hk : ∀ i, 1 ≤ K i := fun i => by
      unfold K
      exact_mod_cast (show 1 ≤ size P i from Nat.succ_pos _)
    have hm := lemma_9_2 (f:=fun a x => F x a) (K:=K) hk
      (fun a => weighted_record P Ts ht (u a) z)
      (fun a x => parity_of_agree (compile_agrees P (Q x) (hr x) Ts ht (u a) (hu a)
        (z x) (hz x)).symm (hf x a)) hh
    unfold words at hm
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at hm
    have hk' : ∀ i, 0 < 12*K i := fun i => by linarith [hk i]
    have hv : ∏ i, 12*K i ≤ (2:ℝ)^(4*Fintype.card I+S) := by
      rw [prod_mul_distrib,prod_const,card_univ,pow_add,pow_mul]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by unfold K; exact_mod_cast size_bound hg P hs)
        (prod_nonneg fun i _ => by linarith [hk i]) (by positivity)
    have hl := Real.log_le_log (prod_pos (fun i _ => hk' i)) hv
    rw [Real.log_prod (fun i _ => (hk' i).ne'),Real.log_pow] at hl
    have hp : 0 < ((Set.range F).ncard:ℝ) := by exact_mod_cast (by omega : 0 < (Set.range F).ncard)
    have hb : Real.log (Set.range F).ncard ≤ Real.log ((2:ℝ)^(8*Fintype.card I+2*S)) := by
      rw [Real.log_pow]
      push_cast at hl ⊢
      linarith
    exact_mod_cast (Real.log_le_log_iff hp (by positivity)).mp hb
  · rw [show (Set.range F).ncard = 0 by omega]
    exact Nat.zero_le _
end
end TensorLimits.GraphCount
