import Geometry.Tails

/-! # Counting functions with too few good fibres

The first moment suffices for a dense good set. For a set of density at
least 1/16 we use orthogonality of the centered coordinate indicators. -/
noncomputable section
namespace TensorLimits.Tails
open Finset
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]

def sparse (G : Finset α) (β : Type) [Fintype β] (c : ℕ) :=
  univ.filter (fun T : β → α => c * (univ.filter (fun i => T i ∈ G)).card < Fintype.card β)

private def dev (G : Finset α) (x : α) : ℝ :=
  G.card - Fintype.card α * (if x ∈ G then (1:ℝ) else 0)

private lemma dev_zero (G : Finset α) : ∑ x, dev G x = 0 := by
  unfold dev
  rw [sum_sub_distrib,←mul_sum,sum_boole]
  simp

private lemma dev_sq (G : Finset α) (x : α) :
    dev G x * dev G x ≤ (Fintype.card α : ℝ)^2 := by
  have h : (G.card : ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ G
  have h' : (0:ℝ) ≤ G.card := by positivity
  rw [←pow_two]
  apply sq_le_sq'
  · unfold dev
    split <;> linarith
  · unfold dev
    split <;> linarith

private lemma eval_dev (G : Finset α) (i : β) : ∑ T : β → α, dev G (T i) = 0 := by
  let F := fun j (x : α) => if j = i then dev G x else 1
  have h : (∏ j, ∑ x, F j x) = 0 :=
    prod_eq_zero (mem_univ i) (by simp [F,dev_zero])
  rw [Fintype.prod_sum (κ:=fun _ => α) F] at h
  simpa only [F,prod_ite_eq',mem_univ,if_true] using h

private lemma cross_dev (G : Finset α) {i j : β} (hij : i ≠ j) :
    ∑ T : β → α, dev G (T i) * dev G (T j) = 0 := by
  let F := fun k (x : α) => (if k = i then dev G x else 1) * (if k = j then dev G x else 1)
  have h : (∏ k, ∑ x, F k x) = 0 :=
    prod_eq_zero (mem_univ i) (by simp [F,hij,dev_zero])
  rw [Fintype.prod_sum (κ:=fun _ => α) F] at h
  simpa only [F,prod_mul_distrib,prod_ite_eq',mem_univ,if_true] using h

private def deficit (G : Finset α) (T : β → α) : ℝ := ∑ i, dev G (T i)

private lemma deficit_eq (G : Finset α) (T : β → α) :
    deficit G T = (Fintype.card β : ℝ) * G.card -
      Fintype.card α * ((univ.filter (fun i => T i ∈ G)).card : ℝ) := by
  unfold deficit dev
  rw [sum_sub_distrib,←mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul]

private lemma deficit_sq (G : Finset α) (β : Type) [Fintype β] :
    ∑ T : β → α, (deficit G T)^2 ≤
      (Fintype.card β : ℝ) * ((Fintype.card α : ℝ)^Fintype.card β * (Fintype.card α : ℝ)^2) := by
  simp only [deficit,pow_two,sum_mul_sum]
  rw [sum_comm,←nsmul_eq_mul,←card_univ,←sum_const]
  apply sum_le_sum
  intro i _
  rw [sum_comm,sum_eq_single_of_mem i (mem_univ _)]
  · have h := sum_le_sum (s:=univ) (fun T : β → α => fun _ => dev_sq G (T i))
    simpa [Fintype.card_fun,pow_two] using h
  · exact fun j _ hji => cross_dev G (Ne.symm hji)

theorem sparse_half (G : Finset α) (β : Type) [Fintype β] [Nonempty β] :
    (sparse G β 2).card * Fintype.card α ≤
      2 * (Fintype.card α - G.card) * (Fintype.card α)^Fintype.card β := by
  let m := (Fintype.card β : ℝ)
  let a := (Fintype.card α : ℝ)
  let f := fun T : β → α => 2*(deficit G T + m*(a-G.card))
  have hf (T : β → α) : f T =
      2*a*(m - ((univ.filter (fun i => T i ∈ G)).card:ℝ)) := by
    dsimp only [f,m,a]
    rw [deficit_eq]
    ring
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have hg : ∑ T : β → α, deficit G T = 0 := by
    unfold deficit
    rw [sum_comm]
    simp only [eval_dev,sum_const_zero]
  have hu : ((sparse G β 2).card:ℝ) * a * m ≤ 2*(a-G.card)*a^Fintype.card β*m := by
    calc
      _ = ∑ _T ∈ sparse G β 2, a*m := by rw [sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ ∑ T ∈ sparse G β 2, f T := by
        apply sum_le_sum
        intro T hT
        have h : 2*((univ.filter (fun i => T i ∈ G)).card:ℝ) ≤ m := by
          unfold m; exact_mod_cast (mem_filter.mp hT).2.le
        rw [hf]
        linarith only [mul_le_mul_of_nonneg_left h ha]
      _ ≤ ∑ T : β → α, f T := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro T _ _
        rw [hf]
        have h : ((univ.filter (fun i => T i ∈ G)).card:ℝ) ≤ m := by
          unfold m; exact_mod_cast card_le_univ _
        exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
      _ = _ := by
        dsimp only [f]
        rw [←mul_sum,sum_add_distrib,hg,sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
        unfold a
        ring
  have h := le_of_mul_le_mul_right hu hm
  unfold a at h
  rw [←Nat.cast_sub (card_le_univ G)] at h
  exact_mod_cast h

theorem sparse_small (G : Finset α) (β : Type) [Fintype β] [Nonempty β]
    (hG : Fintype.card α ≤ 16 * G.card) :
    (sparse G β 32).card * Fintype.card β ≤
      1024 * (Fintype.card α)^Fintype.card β := by
  by_cases hn : Fintype.card α = 0
  · have he : (sparse G β 32).card ≤ 0 :=
      (card_le_univ _).trans (by rw [Fintype.card_fun,hn,zero_pow (Fintype.card_pos.ne')])
    rw [Nat.eq_zero_of_le_zero he,zero_mul]
    exact Nat.zero_le _
  let m := (Fintype.card β : ℝ)
  let a := (Fintype.card α : ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have ha : 0 < a := by unfold a; exact_mod_cast Nat.pos_of_ne_zero hn
  have hu : ((sparse G β 32).card:ℝ) * m * (m*a^2) ≤
      1024*a^Fintype.card β * (m*a^2) := by
    calc
      _ = ∑ _T ∈ sparse G β 32, (m*a)^2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ T ∈ sparse G β 32, 1024*(deficit G T)^2 := by
        apply sum_le_sum
        intro T hT
        have hg : a ≤ 16*(G.card:ℝ) := by unfold a; exact_mod_cast hG
        have h : 32*((univ.filter (fun i => T i ∈ G)).card:ℝ) ≤ m := by
          unfold m; exact_mod_cast (mem_filter.mp hT).2.le
        have hl : m*a ≤ 32*deficit G T := by
          rw [deficit_eq]
          change m*a ≤ 32*(m*G.card - a*_)
          linarith only [mul_le_mul_of_nonneg_left hg hm.le, mul_le_mul_of_nonneg_left h ha.le]
        refine (pow_le_pow_left₀ (by positivity) hl 2).trans ?_
        exact le_of_eq (by ring)
      _ ≤ ∑ T : β → α, 1024*(deficit G T)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [←mul_sum]
        exact (mul_le_mul_of_nonneg_left (deficit_sq G β)
          (show (0:ℝ) ≤ 1024 by norm_num)).trans (le_of_eq (by unfold a m; ring))
  have h := le_of_mul_le_mul_right hu (by positivity)
  unfold a m at h
  exact_mod_cast h

end TensorLimits.Tails
