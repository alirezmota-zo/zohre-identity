import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Smith generators of a column lattice modulo powers of two

Section 4 of *The precision cost of binary incidence tensors*.
The rows may be arbitrary finite coordinate labels. A column is an
integer vector. The reduction keeps precisely the Smith directions
whose coefficients remain nonzero modulo 2^q.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace SmithColumns
open Module Submodule

variable {X Y : Type} {N : Submodule ℤ (X → ℤ)} {n : ℕ}

abbrev Smith (N : Submodule ℤ (X → ℤ)) (n : ℕ) :=
  Basis.SmithNormalForm N X n

abbrev Visible (s : Smith N n) (q : ℕ) := {i : Fin n // ¬ (2 : ℤ)^q ∣ s.a i}

def reduce (q : ℕ) : (X → ℤ) →ₗ[ℤ] (X → ZMod (2^q)) where
  toFun x i := x i
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp [zsmul_eq_mul]

def parity (s : Smith N n) (q : ℕ) : N →ₗ[ℤ] (Visible s q → ZMod 2) where
  toFun v j := s.bN.repr v j.val
  map_add' v w := by ext j; simp
  map_smul' r v := by ext j; simp [zsmul_eq_mul]

theorem parity_onto (s : Smith N n) (q : ℕ) : Function.Surjective (parity s q) := by
  intro v
  let f := fun i : Fin n => if hi : ¬ (2 : ℤ)^q ∣ s.a i then ((v ⟨i, hi⟩).val : ℤ) else 0
  refine ⟨s.bN.equivFun.symm f, ?_⟩
  funext j
  change ((s.bN.equivFun (s.bN.equivFun.symm f) j.val : ℤ) : ZMod 2) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [f, j.property]

theorem killed (q : ℕ) (x : X → ℤ) : (2 : ℤ)^q • reduce q x = 0 := by
  funext i
  change (2 : ℤ)^q • (x i : ZMod (2^q)) = 0
  rw [zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simp), zero_mul]

/-- Parity in a visible Smith direction depends only on the reduced column. -/
theorem parity_zero (s : Smith N n) (q : ℕ) (x : N) (h : reduce q x.val = 0) :
    parity s q x = 0 := by
  have hd : ∀ i, (2 : ℤ)^q ∣ x.val i := by
    intro i
    have hx : (x.val i : ZMod (2^q)) = 0 := congrFun h i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  choose w hw using hd
  have he : x.val = (2 : ℤ)^q • w := by funext i; exact hw i
  funext j
  change ((s.bN.repr x j.val : ℤ) : ZMod 2) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  by_contra hn
  apply j.property
  apply Int.prime_two.pow_dvd_of_dvd_mul_right q hn
  have hs := s.repr_apply_embedding_eq_repr_smul (m := x) (i := j.val)
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hs
  rw [← hs, he, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

theorem parity_congr (s : Smith N n) (q : ℕ) {x y : N}
    (h : reduce q x.val = reduce q y.val) : parity s q x = parity s q y := by
  have hsub : reduce q (x-y : N).val = 0 := by
    rw [Submodule.coe_sub, map_sub, h, sub_self]
  simpa [sub_eq_zero] using parity_zero s q _ hsub

/-- In the kernel of parity every visible Smith coordinate is even,
and every other direction disappears under reduction. -/
theorem parity_half (s : Smith N n) (q : ℕ) {x : N} (h : parity s q x = 0) :
    ∃ y : N, reduce q x.val = (2 : ℤ) • reduce q y.val := by
  have hterm (i : Fin n) : ∃ u : N,
      reduce q ((s.bN.repr x i) • (s.bN i).val) = (2 : ℤ) • reduce q u.val := by
    by_cases hv : ¬(2 : ℤ)^q ∣ s.a i
    · have hz : ((s.bN.repr x i : ℤ) : ZMod 2) = 0 := congrFun h ⟨i,hv⟩
      obtain ⟨a, ha⟩ : (2 : ℤ) ∣ s.bN.repr x i := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      exact ⟨a • s.bN i, by rw [ha, mul_smul, map_smul, Submodule.coe_smul_of_tower]⟩
    · obtain ⟨a, ha⟩ := not_not.mp hv
      refine ⟨0, ?_⟩
      rw [s.snf, ha, mul_smul, map_smul, map_smul, killed]
      simp
  choose u hu using hterm
  refine ⟨∑ i, u i, ?_⟩
  calc
    reduce q x.val = reduce q (∑ i, (s.bN.repr x i) • (s.bN i).val) := by
      exact congrArg (reduce q) (by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg (fun a : N => a.val) (s.bN.sum_repr x).symm)
    _ = _ := by rw [map_sum, Submodule.coe_sum, map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl (fun i _ => hu i)

theorem parity_span [Fintype Y] (s : Smith N n) (q : ℕ) (v : Y → N)
    (h : ∀ x : N, ∃ c : Y → ℤ,
      ∑ i, c i • reduce q (v i).val = reduce q x.val) :
    ⊤ ≤ span (ZMod 2) (Set.range (parity s q ∘ v)) := by
  rw [top_le_span_range_iff_forall_exists_fun]
  intro w
  obtain ⟨x, rfl⟩ := parity_onto s q w
  obtain ⟨c, hc⟩ := h x
  have he : reduce q (∑ i, c i • v i : N).val = reduce q x.val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul] using hc
  refine ⟨fun i => (c i : ZMod 2), ?_⟩
  simpa only [map_sum, map_smul, Int.cast_smul_eq_zsmul, Function.comp_apply] using
    parity_congr s q he

theorem visible_lower [Fintype Y] (s : Smith N n) (q : ℕ) (v : Y → N)
    (h : ∀ x : N, ∃ c : Y → ℤ,
      ∑ i, c i • reduce q (v i).val = reduce q x.val) :
    Fintype.card (Visible s q) ≤ Fintype.card Y := by
  have he := top_unique (parity_span s q v h)
  have hh := finrank_range_le_card (R := ZMod 2) (parity s q ∘ v)
  change finrank (ZMod 2) (span (ZMod 2) (Set.range (parity s q ∘ v))) ≤ _ at hh
  rw [he, finrank_top, finrank_pi] at hh
  exact hh

#print axioms parity_onto
#print axioms killed
#print axioms parity_zero
#print axioms parity_congr
#print axioms parity_half
#print axioms parity_span
#print axioms visible_lower

theorem step [Fintype Y] (s : Smith N n) (q : ℕ) (v : Y → N)
    (hb : ⊤ ≤ span (ZMod 2) (Set.range (parity s q ∘ v))) (x : N) :
    ∃ (c : Y → ℤ) (y : N),
      reduce q x.val = ∑ i, c i • reduce q (v i).val + (2 : ℤ) • reduce q y.val := by
  obtain ⟨c, hc⟩ := (top_le_span_range_iff_forall_exists_fun _).mp hb (parity s q x)
  let t (i : Y) : ℤ := (c i).val
  let z := ∑ i, t i • v i
  have hpar : parity s q z = parity s q x := by
    unfold z
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro i _
    rw [map_smul, ← Int.cast_smul_eq_zsmul (ZMod 2)]
    simp [t]
  obtain ⟨y, hy⟩ := parity_half s q (x := x-z) (by rw [map_sub, hpar, sub_self])
  refine ⟨t, y, ?_⟩
  rw [Submodule.coe_sub, map_sub] at hy
  rw [← hy, show reduce q z.val = ∑ i, t i • reduce q (v i).val by
    simp only [z, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul], add_sub_cancel]

theorem iterate [Fintype Y] (s : Smith N n) (q : ℕ) (v : Y → N)
    (hb : ⊤ ≤ span (ZMod 2) (Set.range (parity s q ∘ v))) (k : ℕ) (x : N) :
    ∃ (c : Y → ℤ) (y : N),
      reduce q x.val = ∑ i, c i • reduce q (v i).val + (2 : ℤ)^k • reduce q y.val := by
  induction k with
  | zero => exact ⟨0, x, by simp⟩
  | succ k ih =>
    obtain ⟨c, y, hy⟩ := ih
    obtain ⟨a, z, hz⟩ := step s q v hb y
    refine ⟨fun i => c i + 2^k * a i, z, ?_⟩
    simp only [hy, hz, add_smul, Finset.sum_add_distrib, smul_add, pow_succ, mul_smul,
      Finset.smul_sum, add_assoc]

/-- The generators are distinct original columns, even when there are
no visible Smith factors. The coefficient ring upstairs is the integers. -/
theorem select [Fintype Y] (s : Smith N n) (q : ℕ) (v : Y → N)
    (h : ∀ x : N, ∃ c : Y → ℤ, ∑ i, c i • v i = x) :
    ∃ (K : Type) (_ : Fintype K) (a : K → Y), Function.Injective a ∧
      Fintype.card K = Fintype.card (Visible s q) ∧
      ∀ x : N, ∃ c : K → ℤ, ∑ i, c i • reduce q (v (a i)).val = reduce q x.val := by
  classical
  have hb : ⊤ ≤ span (ZMod 2) (Set.range (parity s q ∘ v)) := by
    apply parity_span
    intro x
    obtain ⟨c, rfl⟩ := h x
    exact ⟨c, by simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul]⟩
  obtain ⟨K, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) (parity s q ∘ v)
  letI : Finite K := Finite.of_injective a ha
  letI : Fintype K := Fintype.ofFinite K
  rw [← hspan] at hb
  refine ⟨K, inferInstance, a, ha, ?_, ?_⟩
  · rw [← finrank_eq_card_basis (Basis.mk hli hb), finrank_pi]
  · intro x
    obtain ⟨c, y, hc⟩ := iterate s q (v ∘ a) hb q x
    rw [killed, add_zero] at hc
    exact ⟨c, hc.symm⟩

#print axioms step
#print axioms iterate
#print axioms select

def rational : (X → ℤ) →ₗ[ℤ] (X → ℚ) where
  toFun x i := x i
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp [zsmul_eq_mul]

theorem generators [Fintype Y] (v : Y → (X → ℤ)) :
    ∀ x : span ℤ (Set.range v), ∃ c : Y → ℤ, ∑ i, c i • v i = x.val := by
  intro x
  exact (mem_span_range_iff_exists_fun ℤ).mp x.property

/-- An integer basis remains independent over the rationals. -/
theorem rank_lower [Fintype X] [Fintype Y] (v : Y → X → ℤ)
    {m : ℕ} (b : Basis (Fin m) ℤ (span ℤ (Set.range v))) :
    m ≤ finrank ℚ (span ℚ (Set.range (rational ∘ v))) := by
  let L := span ℤ (Set.range v)
  let e := rational.comp L.subtype
  have hinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    funext i
    exact Int.cast_injective (α := ℚ) (congrFun h i)
  have hi : LinearIndependent ℚ (e ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' e (LinearMap.ker_eq_bot.mpr hinj))
  have hs : span ℚ (Set.range (e ∘ b)) ≤ span ℚ (Set.range (rational ∘ v)) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := generators v (b i)
    apply (mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨fun j => (c j : ℚ), ?_⟩
    change _ = rational (b i).val
    rw [← hc, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Int.cast_smul_eq_zsmul]; rfl
  have h := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card hi, Fintype.card_fin] at h

def column (v : Y → X → ℤ) (j : Y) : span ℤ (Set.range v) :=
  ⟨v j, subset_span (Set.mem_range_self j)⟩

theorem column_generates [Fintype Y] (v : Y → X → ℤ) (x : span ℤ (Set.range v)) :
    ∃ c : Y → ℤ, ∑ i, c i • column v i = x := by
  obtain ⟨c, hc⟩ := generators v x
  refine ⟨c, Subtype.ext ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, column] using hc

/-- Entrywise congruence gives one inclusion of the reduced column modules. -/
theorem reduced_columns [Fintype Y] (q : ℕ) {v w : Y → X → ℤ}
    (hw : ∀ j, reduce q (v j) = reduce q (w j)) (x : span ℤ (Set.range v)) :
    ∃ y : span ℤ (Set.range w), reduce q x.val = reduce q y.val := by
  obtain ⟨c, hc⟩ := generators v x
  refine ⟨∑ i, c i • column w i, ?_⟩
  rw [← hc, Submodule.coe_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Submodule.coe_smul_of_tower, map_smul, map_smul, hw]; rfl

/-- Every integer lift has rational rank at least the visible count. -/
theorem lift_rank [Fintype X] [Fintype Y] (q : ℕ) {v w : Y → X → ℤ}
    (s : Smith (span ℤ (Set.range v)) n)
    (hw : ∀ j, reduce q (v j) = reduce q (w j)) :
    Fintype.card (Visible s q) ≤ finrank ℚ (span ℚ (Set.range (rational ∘ w))) := by
  classical
  obtain ⟨m, t⟩ := (span ℤ (Set.range w)).smithNormalForm (Pi.basisFun ℤ X)
  choose u hu using fun i : Fin m => reduced_columns q (fun j => (hw j).symm) (t.bN i)
  refine le_trans ?_ (rank_lower w t.bN)
  rw [← Fintype.card_fin m]
  apply visible_lower s q u
  intro x
  obtain ⟨z, hz⟩ := reduced_columns q hw x
  refine ⟨t.bN.repr z, ?_⟩
  rw [hz]
  have he : reduce q (∑ i, t.bN.repr z i • t.bN i : span ℤ (Set.range w)).val =
      reduce q z.val := by rw [t.bN.sum_repr]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, hu] at he
  exact he

#print axioms generators
#print axioms rank_lower
#print axioms column_generates
#print axioms reduced_columns
#print axioms lift_rank
end SmithColumns
