import RadixTensor
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Prod

/-! Incidence rank and a selected subset of the writing sites. -/
namespace Descending
open Finset Matrix

variable {I S Z : Type}

def incidence [DecidableEq Z] (x : I → S → Z) (k : I → ℕ) (m : ℕ) :
    Matrix {i : I // k i = m} (S × Z) (ZMod 2) :=
  Matrix.of fun i y => if y.2 = x i.val y.1 then 1 else 0

theorem independent_of_rank [Fintype I] [Fintype S] [Fintype Z] [DecidableEq Z]
    (x : I → S → Z) (k : I → ℕ) (m : ℕ)
    (h : (incidence x k m).rank = Fintype.card {i : I // k i = m}) :
    Independent x (fun i => k i = m) := by
  let L := (incidence x k m).mulVecLin
  have hs : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact h
  intro g
  obtain ⟨u,hu⟩ := hs (fun i => (g i.val : ZMod 2))
  refine ⟨fun s z => ((u (s,z)).val : ℤ), ?_⟩
  intro i hi
  have hi' := congrFun hu ⟨i,hi⟩
  have he : (∑ s, u (s,x i s)) = (g i : ZMod 2) := by
    simpa [L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, incidence,
      ite_mul] using hi'
  have hcast : ((rowSum x (fun s z => ((u (s,z)).val : ℤ)) i - g i : ℤ) : ZMod 2) = 0 := by
    simp [rowSum, he]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

theorem extend_table [Fintype S] (x : I → S → Z) (C : Finset S) (d : C → Z → ℤ) :
    ∃ D : S → Z → ℤ, ∀ i, rowSum x D i =
      rowSum (fun i (s : C) => x i s.val) d i := by
  classical
  let D := fun s z => if hs : s ∈ C then d ⟨s,hs⟩ z else 0
  refine ⟨D,?_⟩
  intro i
  unfold rowSum
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun s _ hs => by simp [D, hs])]
  rw [← Finset.sum_attach C (fun s => D s (x i s))]
  exact sum_congr rfl fun s _ => by simp [D, s.property]

/-- Lemma on descending interpolation for the actual incidence matrices.
A includes all sites, while the spacing bound counts the selected sites C only. -/
theorem selected_interpolation [Fintype I] [Fintype S] [Nonempty S]
    [Fintype Z] [DecidableEq Z] (x : I → S → Z) (A : S → Z → ℤ)
    (C : Finset S) (a : I → ℕ) (R f : ℕ) (T : I → ℤ) (w : ℤ) (hw : 0 < w)
    {K : ℝ} (hK : 0 < K) (hf : 4 * (w:ℝ) * K ≤ 2^f)
    (ha : ∀ i, ∑ s, A s (x i s) = (a i : ℤ)) (hr : ∀ i, a i < R)
    (marked : ℕ → Prop)
    (hrank : ∀ m < R, marked m →
      (incidence (fun i (s : C) => x i s.val) a m).rank = Fintype.card {i : I // a i = m})
    (hgap : ∀ i, ¬ marked (a i) → T i = 0 ∧
      ∃ L : ℕ, (C.card : ℤ) ≤ ((2 : ℤ)^f)^L ∧
        ∀ j, a i < j → j < R → marked j → a i + L < j) :
    ∃ u : S → Z → ℚ, ∀ i, ∃ y g : ℤ,
      (2:ℚ)^(2*R*f) * (∏ s, u s (x i s)) = y ∧
      |(T i:ℝ) - ((↑(∏ s, u s (x i s)) : ℝ) + (w:ℝ)*g)| < K⁻¹ := by
  let B := (2:ℤ)^f
  have hb : 0 < B := by unfold B; positivity
  let k := fun i => R-1-a i
  let active := fun m => m < R ∧ marked (R-1-m)
  let z := fun i (s : C) => x i s.val
  have hk (i) : a i + k i + 1 = R := by unfold k; have := hr i; omega
  have hadm : Admissible z k active B T := by
    constructor
    · intro m hm g
      have hl := hm.1
      obtain ⟨c,hc⟩ := independent_of_rank z a (R-1-m)
        (hrank _ (by omega) hm.2) g
      refine ⟨c,?_⟩
      intro i hi
      exact hc i (by have := hk i; omega)
    · intro i hi
      have hki := hk i
      have hn : ¬ marked (a i) := by
        intro h
        exact hi ⟨by omega, by rwa [show R-1-k i = a i by omega]⟩
      obtain ⟨ht,L,hl,hg⟩ := hgap i hn
      refine ⟨ht,L,by simpa only [Fintype.card_coe] using hl,?_⟩
      intro m hm ha'
      have := hg (R-1-m) (by omega) (by omega) ha'.2
      omega
  obtain ⟨d,_,hd⟩ := interpolate z k active T f hw hadm R
  obtain ⟨D,hD⟩ := extend_table x C d
  obtain ⟨u,hu⟩ := factor x A D a ha B w hb R
  refine ⟨u,?_⟩
  intro i
  have hd' : Fits B w (k i) (T i) (rowSum x D i) := by
    rw [hD]
    exact hd i (by have := hk i; omega)
  obtain ⟨g,hg⟩ := integer_error (B := B) (by omega) (hk i) i hd'
  refine ⟨numerator x D B w R (a i) i, -g, ?_, ?_⟩
  · rw [mul_comm (2*R), pow_mul]
    simpa only [B, Int.cast_pow, Int.cast_ofNat] using hu i
  · have he : |(T i:ℚ) - ((∏ s, u s (x i s)) + (w:ℚ)*(-g:ℤ))| ≤ ((w:ℚ)+1)/2^f := by
      simpa only [B, Int.cast_pow, Int.cast_ofNat] using error_cast hb (hu i) hg
    have he' : |(T i:ℝ) - ((↑(∏ s, u s (x i s)) : ℝ) + (w:ℝ)*(-g:ℤ))| ≤
        ((w:ℝ)+1)/2^f := by exact_mod_cast he
    apply he'.trans_lt
    rw [← one_div, div_lt_div_iff₀ (by positivity) hK, one_mul]
    have h1 : (w : ℝ)+1 < 4*w := by exact_mod_cast (by omega : w+1 < 4*w)
    exact (mul_lt_mul_of_pos_right h1 hK).trans_le hf

#print axioms independent_of_rank
#print axioms extend_table
#print axioms selected_interpolation
end Descending
