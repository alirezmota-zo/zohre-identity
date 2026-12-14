import Geometry.Cancellation
import Geometry.Grid

/-! A bridge to the grid and modular tolerance of (1.1).
The exponent U bounds the product of the (2 + r_j) by 2^U. -/
namespace TensorLimits.Products
open TensorLimits.Signatures TensorLimits.Depth TensorLimits.Lifts
open scoped Classical
noncomputable section
variable {M k N U : ℕ}

def exactClass (k N U : ℕ) : Set (Address k N → Bool) :=
  {f | ∃ (M : ℕ) (r : Fin M → ℕ) (u : Tables M k N)
      (b : ℕ) (w : ℤ) (K : ℚ), Charge U r ∧
      (∀ j a, Local ((2:ℚ)^r j * raw u j a)) ∧
      2 ∣ w ∧ (2:ℚ)^b < K ∧
      ∀ a, Entry (if f a then 1 else 0) w K b (∑ j, raw u j a)}

theorem exact_subset : exactClass k N U ⊆ labels k N U := by
  rintro f ⟨m,r,u,b,w,K,hr,hu,hw,hK,ha⟩
  refine ⟨m,r,u,hr,hu,fun a => ?_⟩
  obtain ⟨z,hd,hz⟩ := (entry_iff hK).mp (ha a)
  refine ⟨1,z,rfl,by rw [Int.cast_one,one_mul,hz],?_⟩
  obtain ⟨t,ht⟩ := hw.trans hd
  omega

theorem corollary_9_4 (hk : 0 < k) (hn : 0 < N) (U : ℕ) :
    (exactClass k N U).ncard ≤ 2^(14*k*N*U) :=
  (Set.ncard_le_ncard exact_subset).trans (cancellation_bound hk hn U)

/-- On any s specified positions with 14 k N U < s there is a labeling
for which every representation has charge greater than U. -/
theorem hard_labelling (hk : 0 < k) (hn : 0 < N) {s : ℕ}
    (h : 14*k*N*U < s) (pos : Fin s → Address k N) :
    ∃ b : Fin s → Bool, ∀ f ∈ exactClass k N U, ¬ ∀ i, f (pos i) = b i := by
  by_contra! hs
  apply h.not_ge
  apply shattering hk hn U s pos
  intro b
  obtain ⟨f,hf,hb⟩ := hs b
  exact ⟨f,exact_subset hf,hb⟩

end
end TensorLimits.Products
