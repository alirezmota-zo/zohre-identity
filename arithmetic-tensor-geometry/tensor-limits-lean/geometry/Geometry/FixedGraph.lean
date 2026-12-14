import Geometry.DegreeCount

/-! Uniform depth, output-size and shattering forms of the fixed graph upper bound. -/
namespace TensorLimits.GraphCount
noncomputable section
open TensorLimits.Records TensorLimits.Charge TensorLimits.Signatures TensorLimits.Depth
open Finset
open scoped Classical
variable {A E I : Type} {d : ℕ} {g : Graph (Fin d) E I}

def AtDepth (g : Graph (Fin d) E I) (k : E → ℚ) (x : I → ℚ) (r : ℕ) : Prop :=
  ∀ s, Good g g.root s → ∀ n, Valuation (product (atomValue g k x) s) n → -(r:ℤ) ≤ n

def family (G : DAG g) (k : E → ℚ) (mask : A → E → Bool) (r : ℕ) : Set (A → Bool) :=
  {F | ∃ x : I → ℚ, AtDepth g k x r ∧ ∀ a, ∃ f : Fin d → ℚ, Circuit G (masked k mask a) x f ∧
    ∃ z : ℤ, f g.root = (z : ℚ) ∧ z % 2 = if F a then 1 else 0}

theorem depth_subset (G : DAG g) (k : E → ℚ) (mask : A → E → Bool) (r : ℕ) :
    family G k mask r ⊆ readings G k mask (d * bits r) := by
  rintro F ⟨x,hx,hf⟩
  refine ⟨x,⟨fun _ => r,fun v => by dsimp; omega,?_,fun s hs _ _ => hx s hs⟩,?_⟩
  · simp
  · intro a
    obtain ⟨f,hc,z,hz,ht⟩ := hf a
    exact ⟨f,hc,1,z,by decide,by simp [hz],by rw [ht]; split <;> decide⟩

variable [Fintype A] [Fintype E] [Fintype I]

theorem corollary_9_6_upper (G : DAG g) (k : E → ℚ) (hk : ∀ e, Valuation (k e) 0)
    (mask : A → E → Bool) (r : ℕ) :
    (family G k mask r).ncard ≤ 2^min (Fintype.card A) (24*d*min d (2+r).log2) := by
  have hg : Function.Injective g.leaf := by
    intro i j hij
    exact Sum.inr.inj (G.exclusive (.inr i) j hij)
  have hp : Fintype.card I ≤ d := by simpa using Fintype.card_le_of_injective _ hg
  have hd : 1 ≤ d := by have := g.root.isLt; omega
  have h0 := Set.ncard_le_ncard (Set.subset_univ (family G k mask r))
  have hall : (family G k mask r).ncard ≤ 2^Fintype.card A := by
    simpa [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun] using h0
  rcases le_total (Fintype.card A) (24*d*min d (2+r).log2) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  apply le_trans (Set.ncard_le_ncard (depth_subset G k mask r))
  rcases le_total d (2+r).log2 with hl|hl
  · rw [min_eq_left hl]
    apply le_trans (degree_readings _ _ _ _)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) hp)
  · rw [min_eq_right hl]
    apply le_trans (theorem_9_1 _ _ hk _ _)
    apply Nat.pow_le_pow_right (by decide)
    have hn : 1 ≤ (2+r).log2 := (Nat.le_log2 (by omega)).mpr (by simp)
    have hb : bits (r:ℤ) ≤ 2*(2+r).log2 := by
      have hl' := bits_mono (show (r:ℤ) ≤ ↑(r+1:ℕ) by omega)
      have he : bits ((r+1:ℕ):ℤ) = (2+r).log2 + 1 := by
        simp [bits,show r+1+1 = 2+r by omega]; omega
      omega
    nlinarith [Nat.mul_le_mul_left d hb,Nat.mul_le_mul_left d hn]

theorem shattering_bound (G : DAG g) (k : E → ℚ) (hk : ∀ e, Valuation (k e) 0)
    (mask : A → E → Bool) (r m : ℕ) (v : Fin m → A)
    (h : ∀ b : Fin m → Bool, ∃ F ∈ family G k mask r, ∀ i, F (v i) = b i) :
    m ≤ min (Fintype.card A) (24*d*min d (2+r).log2) := by
  choose f hf he using h
  have hi : Function.Injective f := by
    intro a b hab
    ext i
    rw [← he a,hab,he]
  have hb := Set.ncard_le_ncard (show Set.range f ⊆ family G k mask r by
      rintro _ ⟨b,rfl⟩; exact hf b)
  rw [Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] at hb
  exact (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
    (hb.trans (corollary_9_6_upper G k hk mask r))
end
end TensorLimits.GraphCount
