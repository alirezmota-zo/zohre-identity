import Geometry.Profiles

/-! # Charging the local valuation records (§9.1)

The vector of lengths costs at most S+d binary digits by a geometric
mass argument. Once the lengths are fixed, the threshold values and
the residues each cost at most S digits.
-/
namespace TensorLimits.Charge
open Finset
open scoped Classical
noncomputable section

def bits (t : ℤ) : ℕ := if t < 0 then 0 else (t.toNat+1).log2 + 1

def tag {d : ℕ} (t m : Fin d → ℤ) : Fin d → ℤ × ℤ :=
  fun i => (t i, if t i < 0 then 0 else m i % ((2:ℤ)^bits (t i)))

theorem bits_bound (t : ℤ) : t.toNat + 1 ≤ 2^bits t := by
  unfold bits
  split
  · simp [show t.toNat = 0 by omega]
  · exact (Nat.lt_log2_self (n := t.toNat+1)).le

private def lengths (d S : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => range (S+1)).filter fun b => (∑ i, b i) ≤ S

private theorem lengths_mem {d S : ℕ} {b : Fin d → ℕ} (hb : (∑ i, b i) ≤ S) :
    b ∈ lengths d S := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,hb⟩
  intro i
  exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (f := b)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hb))

private def mass (j : ℕ) : ℝ := (1/2:ℝ)^(j+1)

private theorem mass_pos (j : ℕ) : 0 ≤ mass j := by unfold mass; positivity

private theorem mass_bound (n : ℕ) : ∑ j ∈ range n, mass j ≤ 1 := by
  have he : ∑ j ∈ range n, mass j = 1 - (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,mass,pow_succ]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

private theorem lengths_bound (d S : ℕ) : (lengths d S).card ≤ 2^(S+d) := by
  let F (b : Fin d → ℕ) := ∏ i, mass (b i)
  have hn (b : Fin d → ℕ) : 0 ≤ F b := prod_nonneg fun _ _ => mass_pos _
  have hu : ∑ b ∈ lengths d S, F b ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun b _ _ => hn b))
    unfold F
    rw [← prod_univ_sum (fun _ : Fin d => range (S+1)) (fun _ j => mass j)]
    exact prod_le_one (fun _ _ => sum_nonneg fun _ _ => mass_pos _) (fun _ _ => mass_bound _)
  have hc (b : Fin d → ℕ) (hb : b ∈ lengths d S) :
      1 ≤ F b * (2:ℝ)^(S+d) := by
    have hh : (∑ i, b i) ≤ S := (mem_filter.mp hb).2
    unfold F mass
    rw [prod_pow_eq_pow_sum,one_div,inv_pow,inv_mul_eq_div]
    apply (one_le_div (by positivity)).mpr
    apply pow_le_pow_right₀ (by norm_num)
    simpa [sum_add_distrib] using Nat.add_le_add_right hh d
  have ht := Finset.sum_le_sum hc
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_mul] at ht
  have := ht.trans (mul_le_of_le_one_left (by positivity) hu)
  exact_mod_cast this

private def alphabet (n : ℕ) : Finset (ℤ × ℤ) :=
  (range (2^n) ×ˢ range (2^n)).image fun p => ((p.1:ℤ)-1,(p.2:ℤ))

private theorem alphabet_bound (n : ℕ) : (alphabet n).card ≤ 2^(2*n) := by
  unfold alphabet
  apply card_image_le.trans
  rw [card_product,card_range,← pow_add,two_mul]

private theorem alphabet_mem (t m : ℤ) (ht : -1 ≤ t) :
    (t, if t < 0 then 0 else m % ((2:ℤ)^bits t)) ∈ alphabet (bits t) := by
  have hfirst : (t+1).toNat < 2^bits t := by
    unfold bits
    split
    · simp [show (t+1).toNat = 0 by omega]
    · have := Nat.lt_log2_self (n := t.toNat+1)
      omega
  let r := if t < 0 then (0:ℤ) else m % ((2:ℤ)^bits t)
  have hr : 0 ≤ r ∧ r < ((2:ℤ)^bits t) := by
    unfold r
    split
    · exact ⟨by decide,by positivity⟩
    · exact ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩
  refine mem_image.mpr ⟨((t+1).toNat,r.toNat),mem_product.mpr
    ⟨mem_range.mpr hfirst,mem_range.mpr ?_⟩,?_⟩
  · have h' : r < ((2^bits t:ℕ):ℤ) := by exact_mod_cast hr.2
    change r.toNat < 2^bits t
    omega
  · change (((t+1).toNat:ℤ)-1,(r.toNat:ℤ)) = (t,r)
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)

private def box {d : ℕ} (b : Fin d → ℕ) : Finset (Fin d → ℤ × ℤ) :=
  Fintype.piFinset fun i => alphabet (b i)

private theorem box_bound {d S : ℕ} (b : Fin d → ℕ) (hb : b ∈ lengths d S) :
    (box b).card ≤ 2^(2*S) := by
  have hh : (∑ i, b i) ≤ S := (mem_filter.mp hb).2
  rw [box,Fintype.card_piFinset]
  apply le_trans (prod_le_prod' (fun i _ => alphabet_bound (b i)))
  rw [prod_pow_eq_pow_sum,← Finset.mul_sum]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hh)

theorem codes (d S : ℕ) : ∃ s : Finset (Fin d → ℤ × ℤ), s.card ≤ 2^(3*S+d) ∧
    ∀ t m : Fin d → ℤ, (∀ i, -1 ≤ t i) → (∑ i, bits (t i)) ≤ S → tag t m ∈ s := by
  refine ⟨(lengths d S).biUnion box,?_,?_⟩
  · calc
      _ ≤ ∑ b ∈ lengths d S, (box b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ lengths d S, 2^(2*S) := sum_le_sum fun b hb => box_bound b hb
      _ = (lengths d S).card * 2^(2*S) := by rw [sum_const,smul_eq_mul]
      _ ≤ 2^(S+d)*2^(2*S) := Nat.mul_le_mul_right _ (lengths_bound _ _)
      _ = 2^(3*S+d) := by rw [← pow_add]; congr 1; omega
  · intro t m ht hs
    refine mem_biUnion.mpr ⟨fun i => bits (t i),lengths_mem hs,?_⟩
    exact Fintype.mem_piFinset.mpr (fun i => alphabet_mem (t i) (m i) (ht i))

end
end TensorLimits.Charge
