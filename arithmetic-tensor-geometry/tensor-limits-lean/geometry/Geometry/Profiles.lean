import Geometry.Weights
import Mathlib.Data.Set.Card

/-! The union over all precision profiles can be counted without
separately summing bit lengths. A telescoping probability on ℕ suffices. -/
namespace TensorLimits.Products
noncomputable section
open Finset Real
open scoped Classical
variable {M U k N : ℕ}

def Charge (U : ℕ) (r : Fin M → ℕ) := ∏ j, (2 + r j) ≤ 2^U

lemma size_le {r : Fin M → ℕ} (h : Charge U r) : M ≤ U := by
  have h₁ : 2^M ≤ ∏ j, (2 + r j) := by
    simpa using (Finset.prod_le_prod' (s:=univ) (f:=fun _ : Fin M => (2:ℕ))
      (g:=fun j => 2 + r j) (fun j _ => Nat.le_add_right _ _))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h₁.trans h)

def profiles (M U : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset (fun _ : Fin M => range (2^U))).filter (Charge U)

lemma mem_profiles {r : Fin M → ℕ} : r ∈ profiles M U ↔ Charge U r := by
  rw [profiles,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_range]
  have ht : 2 + r i ≤ 2^U := (Finset.single_le_prod' (f:=fun j => 2 + r j)
    (fun j _ => Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right 2 (r j))) (mem_univ i)).trans h
  omega

private def mass (j : ℕ) := (1+(j:ℝ))⁻¹ - (2+(j:ℝ))⁻¹

private lemma mass_bound (j : ℕ) : 1 ≤ mass j * (2+(j:ℝ))^2 := by
  have h : mass j * (2+(j:ℝ))^2 = (2+(j:ℝ))/(1+j) := by
    unfold mass
    field_simp
    ring
  rw [h, le_div_iff₀ (by positivity)]
  linarith

private lemma mass_pos (j : ℕ) : 0 ≤ mass j := by
  unfold mass
  rw [← one_div, ← one_div (2+(j:ℝ))]
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

private lemma mass_sum (n : ℕ) : ∑ j ∈ range n, mass j ≤ 1 := by
  have he : ∑ j ∈ range n, mass j = 1 - (1+(n:ℝ))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,mass,Nat.cast_succ,show (1:ℝ)+(n+1) = 2+n by ring]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem profile_card (M U : ℕ) : (profiles M U).card ≤ 2^(2*U) := by
  let F (r : Fin M → ℕ) := ∏ j, mass (r j)
  have hn (r : Fin M → ℕ) : 0 ≤ F r := prod_nonneg fun _ _ => mass_pos _
  have hu : ∑ r ∈ profiles M U, F r ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ => hn r))
    unfold F
    rw [← prod_univ_sum (fun _ : Fin M => range (2^U)) (fun _ j => mass j)]
    exact prod_le_one (fun _ _ => sum_nonneg fun _ _ => mass_pos _) (fun _ _ => mass_sum _)
  have hb (r : Fin M → ℕ) (hr : r ∈ profiles M U) : 1 ≤ F r * (2:ℝ)^(2*U) := by
    have hr' : ∏ j, (2+(r j:ℝ)) ≤ (2:ℝ)^U := by
      have h : ∏ j, (2+r j) ≤ 2^U := mem_profiles.mp hr
      exact_mod_cast h
    calc
      1 ≤ ∏ j, (mass (r j) * (2+(r j:ℝ))^2) := by
        simpa using (Finset.prod_le_prod (s := univ) (f := fun _ : Fin M => (1:ℝ))
          (g := fun j => mass (r j) * (2+(r j:ℝ))^2) (fun _ _ => zero_le_one)
          (fun j _ => mass_bound (r j)))
      _ = F r * (∏ j, (2+(r j:ℝ)))^2 := by rw [prod_mul_distrib,prod_pow]
      _ ≤ _ := by
        rw [Nat.mul_comm 2, pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (prod_nonneg fun _ _ => by positivity) hr' 2) (hn _)
  have hh := Finset.sum_le_sum hb
  rw [sum_const, nsmul_eq_mul, mul_one, ← sum_mul] at hh
  have := hh.trans (mul_le_of_le_one_left (by positivity) hu)
  exact_mod_cast this

theorem profile_log {r : Fin M → ℕ} (hr : Charge U r) :
    ∑ j, Real.log (12*(1+(r j:ℝ))) ≤ 5*U*Real.log 2 := by
  have hm := size_le hr
  have hs : ∏ j, 12*(1+(r j:ℝ)) ≤ (2:ℝ)^(5*U) := by
    have hr' : ∏ j, (2+(r j:ℝ)) ≤ (2:ℝ)^U := by unfold Charge at hr; exact_mod_cast hr
    calc
      _ ≤ ∏ j, (2:ℝ)^4 * (2+(r j:ℝ)) :=
        prod_le_prod (fun _ _ => by positivity) (fun j _ => by norm_num; linarith [(Nat.cast_nonneg (α:=ℝ) (r j))])
      _ ≤ (2:ℝ)^(4*M) * 2^U := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul]
        exact mul_le_mul_of_nonneg_left hr' (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht := Real.log_le_log (prod_pos fun _ _ => by positivity) hs
  rw [Real.log_prod (fun i _ => by positivity),Real.log_pow] at ht
  simpa using ht

theorem union_bound {A I : Type} [Fintype A] (B : ℕ) (s : Finset I)
    (F : I → Set A) (h : ∀ i ∈ s, (F i).ncard ≤ B) :
    {a : A | ∃ i ∈ s, a ∈ F i}.ncard ≤ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul,add_comm]
    have he : {a : A | ∃ j ∈ insert i s, a ∈ F j} =
        F i ∪ {a : A | ∃ j ∈ s, a ∈ F j} := by
      ext a
      simp only [Set.mem_setOf_eq,mem_insert,Set.mem_union]
      constructor
      · rintro ⟨j,rfl|hj,hj'⟩
        · exact Or.inl hj'
        · exact Or.inr ⟨j,hj,hj'⟩
      · rintro (ha|⟨j,hj,hj'⟩)
        · exact ⟨i,Or.inl rfl,ha⟩
        · exact ⟨j,Or.inr hj,hj'⟩
    rw [he]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
      (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj)))

end
end TensorLimits.Products
