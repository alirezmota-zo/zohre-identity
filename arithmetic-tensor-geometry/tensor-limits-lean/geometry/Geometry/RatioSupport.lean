import TensorLimits.Signatures
import TensorLimits.Depth
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Max

/-! Polynomial evaluation and the zero patterns of rational minors.
No sign-pattern bound is required for support data in Lemma 7.2. -/
namespace TensorLimits.RatioSupport
open TensorLimits.Depth TensorLimits.Signatures
open Finset Module
open scoped Classical

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X] {d : ℕ}

private def bounded (e : I → ℕ) (d : ℕ) : Prop := ∀ i, e i ≤ d

omit [Fintype I] in
private theorem rules : WeightRules (bounded (I:=I)) where
  unit _ := le_rfl
  mul h h' i := Nat.add_le_add (h i) (h' i)
  mono h hi i := (h i).trans hi

omit [Fintype X] in
private theorem eval_weight (f : Poly I) (z : X → I → ℚ) :
    Weighted bounded univ.toList z (f.wdeg (fun _ => 1)) (fun x => f.eval (z x)) := by
  induction f with
  | c q =>
    have hc := Weighted.term (u:=z) (is:=univ.toList) rules.unit
    simpa only [powerProduct_zero,mul_one,Poly.eval,Poly.wdeg] using hc.smul q
  | v i =>
    let e : I → ℕ := fun j => if j = i then 1 else 0
    have he : bounded e 1 := by intro j; unfold e; split <;> decide
    have hm (u : I → ℚ) (l : List I) :
        powerProduct u e l = (l.map fun j => (u j)^(e j)).prod := by
      induction l with
      | nil => simp [powerProduct]
      | cons j l h => simp [powerProduct,h]
    have hv (x : X) : powerProduct (z x) e univ.toList = z x i := by
      rw [hm,Finset.prod_map_toList,Finset.prod_eq_single i]
      · simp [e]
      · intro b _ hne
        simp [e,hne]
      · simp
    simpa only [hv,Poly.eval,Poly.wdeg] using Weighted.term (is:=univ.toList) (u:=z) he
  | add p q hp hq =>
    exact Weighted.add (hp.mono rules (le_max_left _ _)) (hq.mono rules (le_max_right _ _))
  | mul p q hp hq => exact hp.mul rules hq

/-- The box of exponents bounds the dimension of polynomial evaluations. -/
theorem card_le (f : X → Poly I) (hf : ∀ x, (f x).wdeg (fun _ => 1) ≤ d)
    (z : X → I → ℚ) (h : LinearIndependent ℚ (fun x y => (f x).eval (z y))) :
    Fintype.card X ≤ (d+1)^Fintype.card I := by
  let mon := fun (e : I → Fin (d+1)) (x : X) =>
    powerProduct (z x) (fun i => (e i).val) univ.toList
  let U := Submodule.span ℚ (Set.range mon)
  have mem (v : X → ℚ) (hv : Weighted bounded univ.toList z d v) : v ∈ U := by
    induction hv with
    | @term e he =>
      exact Submodule.subset_span ⟨fun i => ⟨e i,Nat.lt_succ_of_le (he i)⟩,rfl⟩
    | add _ _ ih ik => exact U.add_mem ih ik
    | smul q _ ih => exact U.smul_mem q ih
  have hs : Submodule.span ℚ (Set.range (fun x y => (f x).eval (z y))) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact mem _ ((eval_weight (f x) z).mono rules (hf x))
  have ht := Submodule.finrank_mono hs
  rw [finrank_span_eq_card h] at ht
  exact ht.trans (by simpa [U,Set.finrank] using (finrank_range_le_card (R:=ℚ) mon))

omit [Fintype I] [Fintype J] in
private theorem product_exists (f : J → Poly I) (hf : ∀ j, (f j).wdeg (fun _ => 1) ≤ d)
    (s : Finset J) : ∃ g : Poly I, g.wdeg (fun _ => 1) ≤ s.card * d ∧
      ∀ z : I → ℚ, g.eval z ≠ 0 ↔ ∀ j ∈ s, (f j).eval z ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.c 1,by simp [Poly.wdeg],by simp [Poly.eval]⟩
  | @insert i s hi ih =>
    obtain ⟨g,hd,hg⟩ := ih
    refine ⟨.mul g (f i),?_,?_⟩
    · rw [Poly.wdeg,card_insert_of_notMem hi,Nat.succ_mul]
      exact Nat.add_le_add hd (hf i)
    · intro z
      simp only [Poly.eval,mul_ne_zero_iff,hg,Finset.forall_mem_insert,and_comm]

/-- Products over nonzero supports give a triangular evaluation family.
A shortest support with nonzero coefficient isolates its own term. -/
theorem support_bound (f : J → Poly I) (hf : ∀ j, (f j).wdeg (fun _ => 1) ≤ d)
    (z : X → I → ℚ)
    (h : ∀ x y : X, (∀ j, (f j).eval (z x) = 0 ↔ (f j).eval (z y) = 0) → x = y) :
    Fintype.card X ≤ (Fintype.card J * d + 1)^Fintype.card I := by
  let S : X → Finset J := fun x => univ.filter fun j => (f j).eval (z x) ≠ 0
  have hs (x : X) (j : J) : j ∈ S x ↔ (f j).eval (z x) ≠ 0 := by simp [S]
  have hinj : Function.Injective S := by
    intro x y he
    apply h
    intro j
    exact not_iff_not.mp ((hs x j).symm.trans ((he ▸ Iff.rfl : j ∈ S x ↔ j ∈ S y).trans (hs y j)))
  choose g hd hg using fun x => product_exists f hf (S x)
  have hv (x y : X) : (g x).eval (z y) ≠ 0 ↔ S x ⊆ S y := by
    rw [hg, Finset.subset_iff]
    simp only [hs]
  apply card_le g (fun x => (hd x).trans (Nat.mul_le_mul_right d (card_le_univ _))) z
  rw [Fintype.linearIndependent_iff]
  intro c hc x
  by_contra hx
  let A := univ.filter (fun y : X => c y ≠ 0)
  have ha (y : X) : y ∈ A ↔ c y ≠ 0 := by simp [A]
  obtain ⟨y,hy,hmin⟩ := exists_min_image A (fun u => (S u).card) ⟨x,(ha x).mpr hx⟩
  have eq := congrFun hc y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
  rw [sum_eq_single y] at eq
  · exact (mul_ne_zero ((ha y).mp hy) ((hv y y).mpr (Subset.refl _))) eq
  · intro u _ hu
    by_cases hu' : c u = 0
    · exact mul_eq_zero_of_left hu' _
    have hu0 : (g u).eval (z y) = 0 := by
      by_contra hn
      exact hu (hinj (eq_of_subset_of_card_le ((hv u y).mp hn) (hmin u ((ha u).mpr hu'))))
    exact mul_eq_zero_of_right _ hu0
  · exact fun hn => False.elim (hn (mem_univ _))

end TensorLimits.RatioSupport
