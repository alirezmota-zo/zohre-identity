import Discovery.Wires
import Discovery.Contraction
import Discovery.Grid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Finite cost bound

A rank lower bound implies a single-summand cut bound and a graph cost bound.
Discovery.Transfer specifies the data needed to obtain the rank bound
from the contraction induction. No additional axiom about tensors is declared.
-/

namespace Discovery.Bound
open Wires Finset
open scoped Classical
noncomputable section

def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

def threshold (n M b q k : ℕ) : ℝ :=
  n - bits M - bits (1 + (b : ℝ) / q) - 6 * k - bits k

theorem log_dimension {n b q k M D : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hm : 0 < M) (hd : 0 < D)
    (h : q * 2^n ≤ k * 64^k * (b+q) * M * D) :
    threshold n M b q k ≤ bits D := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h' : (q:ℝ) * 2^n ≤ (k:ℝ) * 64^k * ((b:ℝ)+q) * M * D := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, show (64 : ℝ) = 2^6 by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  unfold threshold bits
  rw [show (1:ℝ) + (b:ℝ) / q = (b + (q:ℝ)) / q by field_simp; ring,
      Real.log_div (by positivity) hq'.ne']
  field_simp
  linarith

variable {V E A K J : Type} [Fintype V] [Fintype E] [DecidableEq E] [CommSemiring K]
  [Fintype J] [Nonempty J] {src dst : E → V}

omit [Fintype V] [CommSemiring K] [DecidableEq E] in
theorem cut_pos (w : Network V E A K src dst) (s : Side V) : 0 < cutSize w s :=
  Finset.prod_pos (fun e _ => w.pos e.val)

/-- Formula (3) from the arithmetic partition rank inequality. -/
theorem all_cuts (ws : J → Network V E A K src dst)
    {n b q k M : ℕ} (hq : 0 < q) (hk : 0 < k) (hm : Fintype.card J ≤ M)
    (lower : RankLower (fun x => ∑ j, tensor (ws j) x) (q * 2^n) (k * 64^k * (b+q))) :
    ∃ j, ∀ s : Side V, Proper s → threshold n M b q k ≤ bits (cutSize (ws j) s) := by
  obtain ⟨j,hj⟩ := one_network ws lower
  refine ⟨j, fun s hs => log_dimension hq hk (Fintype.card_pos.trans_le hm) (cut_pos _ _) ?_⟩
  exact (hj s hs).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))

section LP
variable [DecidableEq V]
abbrev Complete (V A K : Type) := Network V (V × V) A K Prod.fst Prod.snd

def caps (w : Complete V A K) (u v : V) : ℝ := bits (w.dim (u,v))
def side (S : Finset V) : Side V := fun v => decide (v ∈ S)

omit [Fintype V] [CommSemiring K] [DecidableEq V] in
theorem caps_nonneg (w : Complete V A K) (u v : V) : 0 ≤ caps w u v := by
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast w.pos (u,v))) (Real.log_nonneg (by norm_num))

omit [CommSemiring K] in
theorem cut_identity (w : Complete V A K) (S : Finset V) :
    bits (cutSize w (side S)) = Grid.cut (caps w) S := by
  let f : V × V → ℝ := fun e => bits (w.dim e)
  let p : V × V → Prop := Cross Prod.fst Prod.snd (side S)
  have he : bits (cutSize w (side S)) = ∑ e : {e // p e}, f e.val := by
    unfold cutSize
    rw [Nat.cast_prod]
    unfold bits
    rw [Real.log_prod (fun e _ => by exact_mod_cast (w.pos e.val).ne'), Finset.sum_div]
    rfl
  rw [he, ← Finset.sum_subtype (univ.filter p) (by simp), Finset.sum_filter, Fintype.sum_prod_type]
  unfold Grid.cut
  apply Fintype.sum_congr
  intro u
  apply Fintype.sum_congr
  intro v
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [Cross, side, f, Grid.crossing, hu, hv, caps]

/-- Any graph is represented by putting dimension one on unused slots. -/
theorem cost_lower (ws : J → Complete V A K) {edge : V → V → Prop} {price : V → V → ℝ}
    {τ : ℝ} (opt : Grid.Optimum edge price τ) (hp : ∀ u v, 0 ≤ price u v)
    (support : ∀ j u v, ¬ edge u v → (ws j).dim (u,v) = 1)
    {n b q k M : ℕ} (hq : 0 < q) (hk : 0 < k) (hm : Fintype.card J ≤ M)
    (lower : RankLower (fun x => ∑ j, tensor (ws j) x) (q * 2^n) (k * 64^k * (b+q))) :
    ∃ j, τ * max (threshold n M b q k) 0 ≤ Grid.cost price (caps (ws j)) := by
  obtain ⟨j,hj⟩ := all_cuts ws hq hk hm lower
  refine ⟨j, ?_⟩
  rcases lt_or_ge 0 (threshold n M b q k) with ht | ht
  · rw [max_eq_left ht.le]
    apply Grid.scale_lower opt ht (caps_nonneg _)
    · intro u v h
      simp [caps, support j u v h, bits]
    · rintro S ⟨u,hu⟩ ⟨v,hv⟩
      rw [← cut_identity]
      exact hj _ ⟨⟨u,by simp [side,hu]⟩, ⟨v,by simp [side,hv]⟩⟩
  · rw [max_eq_right ht, mul_zero]
    exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (hp u v) (caps_nonneg _ _ _)

end LP

end
end Discovery.Bound
