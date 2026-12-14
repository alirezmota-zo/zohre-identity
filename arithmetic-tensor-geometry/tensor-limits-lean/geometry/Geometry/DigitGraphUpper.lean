import Geometry.DigitGraph

/-! Quantitative comparison of the complete-reading class with the two
extremal statistics in Theorem 9.7. The domain is a finite set of size D.
All the counts are over one fixed graph at a time. -/
namespace TensorLimits.DigitGraph
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount TensorLimits.Charge
open TensorLimits.Rounding
open scoped Classical
noncomputable section

variable {E I : Type} {d S D b r : ℕ} {g : Graph (Fin d) E I} {w : ℤ} {K : ℚ}

def scale (D S b r : ℕ) : ℕ :=
  min D (S*(min b r + min S (2+r).log2))

theorem full_subset (G : DAG g) (k : E → ℚ) (mask : Fin D → E → Bool)
    (hw : w % 2 = 0) (hk : 2 < K) :
    complete G k mask w K b r ⊆ extensions G k mask b r := by
  rintro F ⟨x,hx,h⟩
  refine ⟨x,hx,fun i => ?_⟩
  obtain ⟨f,hf,hg,hr⟩ := h i
  exact ⟨f,hf,hg,(extends_reading hw hk hr).symm⟩

theorem bit_cost (p d S e r : ℕ) (hp : p ≤ d) (hd : d ≤ S) (hs : 1 ≤ S) :
    listBits p d e (bits r) ≤ 76*(S*(e+min S (2+r).log2)) := by
  have h0 := listBits_le p (d-p) e (bits r)
  rw [Nat.add_sub_of_le hp] at h0
  apply le_trans h0
  have hc : 1 ≤ (2+r).log2 := (Nat.le_log2 (by omega)).mpr (by simp)
  have hl : bits (r:ℤ) ≤ 2*(2+r).log2 := by
    have hl' := bits_mono (show (r:ℤ) ≤ ↑(r+1:ℕ) by omega)
    have he : bits ((r+1:ℕ):ℤ) = (2+r).log2 + 1 := by
      simp [bits,show r+1+1 = 2+r by omega]; omega
    omega
  have ht := Nat.mul_le_mul (show p ≤ S by omega) (show 1+e+min (d-p) (bits r)
    ≤ 3*(e+min S (2+r).log2) by omega)
  have hu := Nat.mul_le_mul_left S (show 1 ≤ e + min S (2+r).log2 by omega)
  rw [Nat.mul_left_comm S 3] at ht
  omega

theorem shattering_implies_count {m : ℕ} (T : Set (Fin D → Bool)) (v : Fin m → Fin D)
    (h : ∀ f : Fin m → Bool, ∃ F ∈ T, ∀ i, F (v i) = f i) :
    2^m ≤ T.ncard := by
  choose F hf he using h
  have hi : Function.Injective F := by
    intro f g hfg
    ext i
    rw [← he f,hfg,he]
  have ht := Set.ncard_le_ncard (show Set.range F ⊆ T by
    rintro _ ⟨f,rfl⟩; exact hf f)
  simpa [Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,
    Fintype.card_fun] using ht

theorem prefix_count {m : ℕ} (T : Set (Fin D → Bool)) (hm : m ≤ D)
    (h : ∀ t : ℕ → Bool, ∃ F ∈ T, ∀ i : Fin D, i.val < m → F i = t i.val) :
    2^m ≤ T.ncard := by
  apply shattering_implies_count T (Fin.castLE hm)
  intro t
  obtain ⟨F,hf,he⟩ := h (fun i => if hi : i < m then t ⟨i,hi⟩ else false)
  exact ⟨F,hf,fun i => by simpa [i.isLt] using he (Fin.castLE hm i) i.isLt⟩

theorem graph_cap [Fintype I] [Fintype E] (G : DAG g) (k : E → ℚ)
    (hu : ∀ e, Valuation (k e) 0) (mask : Fin D → E → Bool) (b r : ℕ)
    (hs : 1 ≤ S) (hd : d ≤ S) :
    (extensions G k mask b r).ncard ≤ 2^(76*scale D S b r) := by
  unfold scale
  rcases le_total D (S*(min b r + min S (2+r).log2)) with H|H
  · rw [min_eq_left H]
    have h0 := Set.ncard_le_ncard (Set.subset_univ (extensions G k mask b r))
    have hall : (extensions G k mask b r).ncard ≤ 2^D := by
      simpa [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun] using h0
    exact hall.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [min_eq_right H]
    have hi : Function.Injective g.leaf := fun i j h =>
      Sum.inr.inj (G.exclusive (.inr i) j h)
    have hp : Fintype.card I ≤ d := by simpa using Fintype.card_le_of_injective _ hi
    exact (extension_bound G k hu mask b r).trans
      (Nat.pow_le_pow_right (by decide) (bit_cost _ _ _ _ _ hp hd hs))

theorem complete_cap [Fintype I] [Fintype E] (G : DAG g) (k : E → ℚ)
    (hu : ∀ e, Valuation (k e) 0) (mask : Fin D → E → Bool) (b r : ℕ)
    (hs : 1 ≤ S) (hd : d ≤ S) (hw : w % 2 = 0) (hk : 2 < K) :
    (complete G k mask w K b r).ncard ≤ 2^(76*scale D S b r) :=
  (Set.ncard_le_ncard (full_subset G k mask hw hk)).trans (graph_cap G k hu mask b r hs hd)

theorem partial_cap [Fintype I] [Fintype E] (G : DAG g) (k : E → ℚ)
    (hu : ∀ e, Valuation (k e) 0) (mask : Fin D → E → Bool) (b r : ℕ)
    (hs : 1 ≤ S) (hd : d ≤ S) (m : ℕ) (v : Fin m → Fin D)
    (h : ∀ t : Fin m → Bool, ∃ (x : I → ℚ) (f : Fin D → Fin d → ℚ), AtDepth g k x r ∧
      (∀ a, Circuit G (masked k mask a) x (f a)) ∧ (∀ a, Grid b (f a g.root)) ∧
      ∀ i, ∃ (w : ℤ) (K : ℚ), w % 2 = 0 ∧ 2 < K ∧ Reads (f (v i) g.root) (t i) w K) :
    m ≤ 76*scale D S b r := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  apply le_trans _ (graph_cap G k hu mask b r hs hd)
  apply shattering_implies_count _ v
  intro t
  obtain ⟨x,f,hx,hf,hg,ht⟩ := h t
  obtain ⟨F,hF,hh⟩ := covers G k mask b r x hx f hf hg
  refine ⟨F,hF,fun i => ?_⟩
  obtain ⟨w,K,hw,hk,he⟩ := ht i
  exact hh _ _ _ _ hw hk he

end
end TensorLimits.DigitGraph
