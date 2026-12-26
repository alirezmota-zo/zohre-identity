import SmithColumns
import Binary.Endpoint
import Binary.Converse

/-!
# Smith threshold for the original shared-factor predicate

Companion to Theorem th:smith. The argument uses rectangular flattenings.
The private grid and minor arguments are adapted from Binary.Converse
in the author's original supplement. Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace SmithWireless
open SmithColumns Discovery Discovery.Binary Discovery.ArithmeticBlock

variable {N : ℕ}

def incidence (A : Table N) (d : ℕ) (y : Fin N) (x : Fin d → Fin N) : ℤ :=
  if ∀ i, A (x i) y = 1 then 1 else 0

theorem incidence_cast (A : Table N) {d : ℕ} (x : Fin d → Fin N) (y : Fin N) :
    (incidence A d y x : ℚ) = target A x y := by simp [incidence, target]

abbrev Lattice (A : Table N) (d : ℕ) :=
  Submodule.span ℤ (Set.range (incidence A d))

theorem integer_columns (A : Table N) {d m : ℕ} (q : ℕ)
    (s : Smith (Lattice A d) m) :
    ∃ (K : Type) (_ : Fintype K) (a : K → Fin N) (c : Fin N → K → ℤ),
      Fintype.card K = Fintype.card (Visible s q) ∧ Function.Injective a ∧
      ∀ (x : Fin d → Fin N) (y : Fin N),
        (2 : ℤ)^q ∣ incidence A d y x - ∑ i, incidence A d (a i) x * c y i := by
  obtain ⟨K, hK, a, ha, he, hc⟩ :=
    SmithColumns.select s q (column _) (column_generates (incidence A d))
  choose c h using fun y => hc (column (incidence A d) y)
  refine ⟨K, hK, a, c, he, ha, ?_⟩
  intro x y
  have hh := congrFun (h y) x
  have hz : ((incidence A d y x - ∑ i, incidence A d (a i) x * c y i : ℤ) :
      ZMod (2^q)) = 0 := by
    rw [Int.cast_sub, sub_eq_zero, Int.cast_sum]
    simp only [Finset.sum_apply, zsmul_eq_mul] at hh
    refine hh.symm.trans (Finset.sum_congr rfl (fun i _ => ?_))
    rw [Int.cast_mul, mul_comm]
    rfl
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

/-- The construction works with all b, including zero, and with unused factors. -/
theorem wireless_upper (A : Table N) {d m n b M q : ℕ} (s : Smith (Lattice A d) m)
    (hm : Fintype.card (Visible s q) ≤ M) : Wireless A n d M b q := by
  classical
  obtain ⟨K, hK, a, c, he, _, hc⟩ := integer_columns A q s
  let f : K → Fin M := (Fin.castLE (he.le.trans hm)) ∘ (Fintype.equivFin K)
  have hf : Function.Injective f :=
    (Fin.castLE_injective _).comp (Fintype.equivFin K).injective
  let u (t : Fin M) (i : Fin N) := Function.extend f
    (fun k => bit (A i (a k))) (fun _ => 0) t
  let v (t : Fin M) (y : Fin N) := Function.extend f
    (fun k => (c y k : ℚ)) (fun _ => 0) t
  let z (x : Fin d → Fin N) (y : Fin N) : ℤ := ∑ i, incidence A d (a i) x * c y i
  refine ⟨u, v, fun x y => target A x y - z x y, fun _ _ => 0, ?_, by simp⟩
  intro x y
  let H (t : Fin M) := (∏ i, u t (x i)) * v t y
  have hsum : ∑ t, H t = (z x y : ℚ) := by
    calc
      _ = ∑ t ∈ Finset.univ.image f, H t := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hi' : ¬ ∃ k, f k = i := by simpa using hi
        unfold H v
        rw [Function.extend_apply' _ _ _ hi', mul_zero]
      _ = _ := by
        rw [Finset.sum_image hf.injOn]
        unfold z
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [H, u, v, hf.extend_apply, Int.cast_mul, incidence_cast, target_product]
  dsimp only
  unfold H at hsum
  rw [hsum]
  refine ⟨by ring, ⟨(2 : ℤ)^b * z x y, by push_cast; rfl⟩, ?_, by simp⟩
  obtain ⟨t, ht⟩ := hc x y
  refine ⟨t, ?_⟩
  rw [← incidence_cast]
  unfold z
  exact_mod_cast ht

#print axioms incidence_cast
#print axioms integer_columns
#print axioms wireless_upper
end SmithWireless
