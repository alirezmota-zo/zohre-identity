import Geometry.ChainBase

/-!
Boolean finite differences turn multiplication into convolution over unions.
For positive weights, every overlapping pair has excess grade at least
the cardinality of its intersection.
-/

noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {q : ℕ}

private lemma split_cons_sum (z : Tag (q+1)) (P : Tag (q+1) × Tag (q+1) → ℤ) :
    ∑ p ∈ splits z, P p =
      ∑ a : Bool, ∑ b : Bool, if (a || b) = z 0 then
        ∑ p ∈ splits (fun i : Fin q => z i.succ), P (Fin.cons a p.1, Fin.cons b p.2)
      else 0 := by
  let c : Bool × Tag q ≃ Tag (q+1) := Fin.consEquiv (fun _ => Bool)
  let e := (Equiv.prodProdProdComm Bool Bool (Tag q) (Tag q)).trans (c.prodCongr c)
  rw [splits, sum_filter, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change (∑ p : Tag q × Tag q, if ∀ i : Fin (q+1),
          ((Fin.cons a p.1 : Tag (q+1)) i || (Fin.cons b p.2 : Tag (q+1)) i) = z i
        then P (Fin.cons a p.1, Fin.cons b p.2) else 0) = _
  by_cases h : (a || b) = z 0 <;> simp [splits, sum_filter, Fin.forall_fin_succ, h]

lemma diff_product (z : Tag q) (F G : Tag q → ℤ) :
    diff z (fun x => F x * G x) = ∑ p ∈ splits z, diff p.1 F * diff p.2 G := by
  induction q with
  | zero =>
    letI : Unique (Tag 0 × Tag 0) := ⟨⟨(Fin.elim0, Fin.elim0)⟩, fun _ => Subsingleton.elim _ _⟩
    rw [splits, sum_filter, Fintype.sum_unique, if_pos (Fin.forall_fin_zero.mpr trivial)]
    rfl
  | succ q ih =>
    rw [split_cons_sum, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases hz : z 0 with
    | false =>
      simpa [diff, hz] using ih (fun i => z i.succ)
          (fun x => F (Fin.cons false x)) (fun x => G (Fin.cons false x))
    | true =>
      simp only [diff, hz, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
        Bool.true_or, Bool.false_or, if_true, if_false, add_zero]
      have he : (fun x : Tag q => F (Fin.cons true x) * G (Fin.cons true x) -
          F (Fin.cons false x) * G (Fin.cons false x)) = (fun x =>
          ((F (Fin.cons true x) - F (Fin.cons false x)) *
            (G (Fin.cons true x) - G (Fin.cons false x))
          + (F (Fin.cons true x) - F (Fin.cons false x)) * G (Fin.cons false x))
          + F (Fin.cons false x) * (G (Fin.cons true x) - G (Fin.cons false x))) := by
        ext
        ring
      rw [he, diff_add, diff_add, ih, ih, ih]

lemma split_clean (U : Fin q → ℕ) (v : Fin q → ℤ) {z : Tag q} {p : Tag q × Tag q}
    (hp : p ∈ splits z) (hc : clean p) :
    wt p.1 + wt p.2 = wt z ∧ grade U p.1 + grade U p.2 = grade U z ∧
      mult v p.1 * mult v p.2 = mult v z := by
  have ho := (mem_filter.mp hp).2
  unfold wt grade mult
  rw [← sum_add_distrib, ← sum_add_distrib, ← prod_mul_distrib]
  refine ⟨sum_congr rfl ?_, sum_congr rfl ?_, prod_congr rfl ?_⟩
  all_goals
    intro i _
    rw [← ho i]
    cases h : p.1 i
    · simp [bval]
    · simp [hc i h, bval]

lemma split_dirty (U : Fin q → ℕ) (hU : ∀ i, 1 ≤ U i) {z : Tag q} {p : Tag q × Tag q}
    (hp : p ∈ splits z) (hc : ¬ clean p) :
    ∃ d, 1 ≤ d ∧ wt p.1 + wt p.2 = wt z + d ∧
      grade U z + d ≤ grade U p.1 + grade U p.2 := by
  have ho := (mem_filter.mp hp).2
  refine ⟨∑ i, bval (p.1 i && p.2 i), ?_, ?_, ?_⟩
  · unfold clean at hc
    push Not at hc
    obtain ⟨i, h₁, h₂⟩ := hc
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨i, mem_univ i, by simp [bval, h₁, h₂]⟩
  · unfold wt
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← ho i]
    cases p.1 i <;> cases p.2 i <;> rfl
  · unfold grade
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← ho i]
    cases p.1 i <;> cases p.2 i <;> simp [bval, hU i]

end TensorLimits.WalshDecode
