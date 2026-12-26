import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Asymptotics Topology

/-! Reciprocal sums and a common exceptional set for countably many tests. -/
noncomputable section
namespace BernoulliTests
open scoped Classical

def wt (S : Set ℕ) (m : ℕ) : ℝ := if m ∈ S then (m:ℝ)⁻¹ else 0
def Thin (S : Set ℕ) := Summable (wt S)

theorem wt_nonneg (S : Set ℕ) (m : ℕ) : 0 ≤ wt S m := by
  unfold wt
  split <;> positivity

theorem sum_comparison {f g : ℕ → ℝ} (hf : Summable f) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ᶠ n in atTop, g n ≤ f n) : Summable g := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact (summable_nat_add_iff N).mp (((summable_nat_add_iff N).mpr hf).of_nonneg_of_le
    (fun _ => hg _) (fun n => hN (n+N) (by omega)))

theorem Thin.small {S T : Set ℕ} (hs : Thin S)
    (h : ∀ᶠ n in atTop, n ∈ T → n ∈ S) : Thin T := by
  apply sum_comparison hs (wt_nonneg T)
  filter_upwards [h] with n hn
  by_cases ht : n ∈ T
  · simp [wt,ht,hn ht]
  · simpa [wt,ht] using wt_nonneg S n

theorem Thin.union {S T : Set ℕ} (hs : Thin S) (ht : Thin T) : Thin (S ∪ T) := by
  apply (Summable.add hs ht).of_nonneg_of_le (wt_nonneg _)
  intro m
  by_cases a : m ∈ S <;> by_cases b : m ∈ T <;>
    simp [wt,a,b]

theorem thin_cover {g : ℕ → ℕ → ℝ} (hg : ∀ k m, 0 ≤ g k m)
    (h : ∀ k, Summable (g k)) (hs : Summable fun k => ∑' m, g k m)
    (S : Set ℕ) (w : ∀ m ∈ S, ∃ k, wt S m ≤ g k m) : Thin S := by
  let f : ℕ × ℕ → ℝ := fun p => g p.1 p.2
  have hf : Summable f := (summable_prod_of_nonneg (f:=f) (fun p => hg _ _)).mpr ⟨h,hs⟩
  have he : ∀ m, ∃ k, wt S m ≤ g k m := by
    intro m
    by_cases hm : m ∈ S
    · exact w _ hm
    · exact ⟨0,by simpa [wt,hm] using hg 0 m⟩
  choose k hk using he
  have hi : Function.Injective (fun m => (k m,m)) := fun _ _ e => congrArg Prod.snd e
  exact (hf.comp_injective hi).of_nonneg_of_le (wt_nonneg S) hk


theorem common_tail (S : ℕ → Set ℕ) (ht : ∀ k, Thin (S k)) :
    ∃ E : Set ℕ, Thin E ∧ ∀ k, ∀ᶠ m in atTop, m ∈ S k → m ∈ E := by
  have tail : ∀ k : ℕ, ∃ N : ℕ, (∑' m, wt (S k) (m+N)) < (1/2:ℝ)^k := by
    intro k
    exact ((tendsto_sum_nat_add (wt (S k))).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^k))).exists
  choose N hN using tail
  let E := {m | ∃ k, N k ≤ m ∧ m ∈ S k}
  let g := fun k m => if N k ≤ m then wt (S k) m else 0
  have hg : ∀ k m, 0 ≤ g k m := by
    intro k m; unfold g; split
    · exact wt_nonneg _ _
    · exact le_rfl
  have hsum : ∀ k, Summable (g k) := by
    intro k
    apply Summable.of_nonneg_of_le (hg k) _ (show Summable (wt (S k)) from ht k)
    intro m
    unfold g; split
    · exact le_rfl
    · exact wt_nonneg _ _
  have htot : Summable (fun k => ∑' m, g k m) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).of_nonneg_of_le (fun k => tsum_nonneg (hg k))
    intro k
    rw [←(hsum k).sum_add_tsum_nat_add (N k)]
    have hz : ∑ i ∈ Finset.range (N k), g k i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [g, Nat.not_le.mpr (Finset.mem_range.mp hi)]
    rw [hz,zero_add]
    simpa [g] using (hN k).le
  refine ⟨E,thin_cover hg hsum htot E ?_,?_⟩
  · intro m hm
    obtain ⟨k,hk,hs⟩ := (show ∃ k, N k ≤ m ∧ m ∈ S k from hm)
    exact ⟨k,by simp [g,hk,wt,hm,hs]⟩
  · intro k
    filter_upwards [eventually_ge_atTop (N k)] with m hm
    exact fun h => ⟨k,hm,h⟩

#print axioms wt_nonneg
#print axioms sum_comparison
#print axioms Thin.small
#print axioms Thin.union
#print axioms thin_cover
#print axioms common_tail
end BernoulliTests
end
