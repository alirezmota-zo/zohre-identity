import Geometry.Tails
import Geometry.Profiles
import Geometry.Normalize
import Geometry.Product

/-! Cancellation cost for exact product readings, Corollary 9.4. -/
namespace TensorLimits.Products
open TensorLimits.Signatures TensorLimits.Weights TensorLimits.Depth
open Finset Real
open scoped Classical
noncomputable section
variable {M U k N : ℕ}
abbrev Address (k N : ℕ) := Fin k → Fin N
abbrev Mask (M k N : ℕ) := Fin M → Fin k → Fin N → Bool
abbrev Tables (M k N : ℕ) := Fin M → Fin k → Fin N → ℚ

def raw (u : Tables M k N) (j : Fin M) (a : Address k N) := ∏ i, u j i (a i)

def labels (k N U : ℕ) : Set (Address k N → Bool) :=
  {f | ∃ (M : ℕ) (r : Fin M → ℕ) (u : Tables M k N), Charge U r ∧
    (∀ j a, Local ((2:ℚ)^r j * raw u j a)) ∧
    ∀ a, Parity (∑ j, raw u j a) (if f a then 1 else 0)}

def cell (r : Fin M → ℕ) (m : Mask M k N) : Set (Address k N → Bool) :=
  {f | ∃ z : Tables M k N, (∀ j i a, Local (z j i a)) ∧
    ∀ a : Address k N, Parity (∑ j, ((2:ℚ)^r j)⁻¹ *
      ∏ i, ((if m j i (a i) then 1 else 0) + 2*z j i (a i))) (if f a then 1 else 0)}

lemma cell_card {r : Fin M → ℕ} (hr : Charge U r) (m : Mask M k N) :
    (cell r m).ncard ≤ 2^(10*k*N*U) := by
  by_cases hh : 1 ≤ (cell r m).ncard
  · let X := cell r m
    let f : Address k N → X → Bool := fun a x => x.val a
    have he : words f = cell r m := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact x.property
      · intro hy
        exact ⟨⟨y,hy⟩,rfl⟩
    have hex : ∀ x : X, ∃ z : Tables M k N, (∀ j i a, Local (z j i a)) ∧
        ∀ a : Address k N, Parity (∑ j, ((2:ℚ)^r j)⁻¹ *
          ∏ i, ((if m j i (a i) then 1 else 0) + 2*z j i (a i))) (if f a x then 1 else 0) :=
      fun x => x.property
    choose z hz hf using hex
    let u : X → Tables M k N := fun x j i a => (if m j i a then 1 else 0) + 2*z x j i a
    have ht := normalized_bound r m u z f (by intros; rfl) hz (fun a x => hf x a)
      (by rwa [he])
    rw [he, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at ht
    have hr' : Real.log (cell r m).ncard ≤ Real.log ((2:ℝ)^(10*k*N*U)) := by
      apply ht.trans
      apply le_trans (mul_le_mul_of_nonneg_left (profile_log hr) (by positivity))
      rw [Real.log_pow]
      push_cast
      exact le_of_eq (by ring)
    have hp : 0 < ((cell r m).ncard:ℝ) := by exact_mod_cast (by omega : 0 < (cell r m).ncard)
    have hl := (Real.log_le_log_iff hp (by positivity)).mp hr'
    exact_mod_cast hl
  · rw [show (cell r m).ncard = 0 by omega]
    exact Nat.zero_le _

def byCount (M k N U : ℕ) : Set (Address k N → Bool) :=
  {f | ∃ r ∈ profiles M U, ∃ m ∈ (univ : Finset (Mask M k N)), f ∈ cell r m}

lemma count_bound (M k N U : ℕ) (hm : M ≤ U) :
    (byCount M k N U).ncard ≤ 2^(2*U+11*k*N*U) := by
  let t := (univ : Finset (Mask M k N))
  let F := fun r : Fin M → ℕ => {f | ∃ m ∈ t, f ∈ cell r m}
  have hrt (r) (hr : r ∈ profiles M U) :
      (F r).ncard ≤ t.card * 2^(10*k*N*U) :=
    union_bound _ t (cell r) (fun m _ => cell_card (mem_profiles.mp hr) m)
  apply le_trans (union_bound _ (profiles M U) F hrt)
  have hc : t.card = 2^(N*k*M) := by
    simp [t,Mask,pow_mul]
  rw [hc]
  apply le_trans (Nat.mul_le_mul_right _ (profile_card M U))
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hl := Nat.mul_le_mul_left (N*k) hm
  nlinarith

/-- A finite bound across all numbers of summands. -/
theorem cancellation_bound (hk : 0 < k) (hn : 0 < N) (U : ℕ) :
    (labels k N U).ncard ≤ 2^(14*k*N*U) := by
  have hsub : labels k N U ⊆
      {f | ∃ M ∈ range (U+1), f ∈ byCount M k N U} := by
    rintro f ⟨M,r,u,hr,hu,hf⟩
    choose m z hz he using (fun j => TensorLimits.Normalize.normalize hk hn (u j) (hu j))
    refine ⟨M,mem_range.mpr (Nat.lt_succ_iff.mpr (size_le hr)), r,mem_profiles.mpr hr,
      m,mem_univ _,z,hz,?_⟩
    intro a
    have h := hf a
    unfold raw at h
    simp_rw [he] at h
    exact h
  apply le_trans (Set.ncard_le_ncard hsub)
  apply le_trans (union_bound _ (range (U+1)) (fun M => byCount M k N U)
    (fun M h => count_bound M k N U (Nat.lt_succ_iff.mp (mem_range.mp h))))
  rw [card_range]
  apply le_trans (Nat.mul_le_mul_right _ (show U+1 ≤ 2^U from Nat.lt_two_pow_self))
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hKN : 1 ≤ k*N := Nat.mul_pos hk hn
  nlinarith [Nat.mul_le_mul_right U hKN]

/-- Whenever all labels on the selected positions have readings of charge at
most U, there are at most 14kNU such positions. -/
theorem shattering (hk : 0 < k) (hn : 0 < N) (U s : ℕ)
    (pos : Fin s → Address k N)
    (hs : ∀ b : Fin s → Bool, ∃ f ∈ labels k N U, ∀ i, f (pos i) = b i) :
    s ≤ 14*k*N*U := by
  have sur : Function.Surjective (fun f : labels k N U => fun i => f.val (pos i)) := by
    intro b
    obtain ⟨f,hf,h⟩ := hs b
    exact ⟨⟨f,hf⟩,funext h⟩
  have hc := Fintype.card_le_of_surjective _ sur
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hc.trans (cancellation_bound hk hn U))

/-- The same count bounds the fraction of random targets with an
approximation by a low-charge complete parity word. -/
theorem prediction (hk : 0 < k) (hn : 0 < N) (U R : ℕ)
    {η : ℝ} (hη : 0 ≤ η) (hh : η ≤ 1/2)
    (hb : ((14*k*N*U : ℕ):ℝ) + R ≤ 2*η^2*(N:ℝ)^k) :
    ((Tails.covered (labels k N U).toFinset η).card:ℝ) * 2^R ≤ 2^(N^k) := by
  have hc := cancellation_bound hk hn U
  rw [Set.ncard_eq_toFinset_card'] at hc
  have hd : Fintype.card (Address k N) = N^k := by simp [Address]
  rw [← hd]
  apply Tails.record_bound _ hη hh hc
  rwa [hd, Nat.cast_pow]

end
end TensorLimits.Products
