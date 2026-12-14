import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sparse active sets. A direct normal-cone argument for Lemma 9.3.
We do not need to triangulate a polytope or to count all of its faces. -/
namespace TensorLimits.Faces

open Finset
noncomputable section
variable {d : ℕ}

private def pack : (d : ℕ) → (Fin d → ℤ) → List Bool
  | 0, _ => []
  | n+1, v => decide (v 0 < 0) ::
    (List.replicate (v 0).natAbs true ++ false :: pack n (fun i => v i.succ))

private lemma pack_len (v : Fin d → ℤ) :
    (pack d v).length = (∑ i, (v i).natAbs) + 2*d := by
  induction d with
  | zero => simp [pack]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [pack, List.length_cons, List.length_append, List.length_replicate, ih]
    omega

private lemma unary {a b : ℕ} {l m : List Bool}
    (h : List.replicate a true ++ false :: l = List.replicate b true ++ false :: m) :
    a = b ∧ l = m := by
  induction a generalizing b with
  | zero => cases b <;> simp_all [List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

private lemma pack_inj {v w : Fin d → ℤ} {l m : List Bool}
    (h : pack d v ++ l = pack d w ++ m) : v = w := by
  induction d with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [pack, List.cons_append, List.append_assoc, List.cons.injEq, decide_eq_decide] at h
    obtain ⟨ha,hb⟩ := unary h.2
    have ht := ih hb
    funext i
    refine Fin.cases ?_ (fun j => congrFun ht j) i
    have hs := h.1
    omega

def radius (v : Fin d → ℤ) : ℕ := ∑ i, (v i).natAbs

private def bits (D : ℕ) (v : Fin d → ℤ) : Fin D → Bool :=
  fun i => (pack d v ++ List.replicate (D - (pack d v).length) false)[i.val]?.getD false

private lemma bits_injective (D : ℕ) {v w : Fin d → ℤ}
    (hv : radius v + 2*d ≤ D) (hw : radius w + 2*d ≤ D)
    (h : bits D v = bits D w) : v = w := by
  let f (u : Fin d → ℤ) := pack d u ++ List.replicate (D - (pack d u).length) false
  have hl : ∀ u, radius u + 2*d ≤ D → (f u).length = D := by
    intro u hu
    simp only [radius] at hu
    simp only [f, List.length_append, List.length_replicate, pack_len]
    omega
  apply pack_inj (l := List.replicate (D - (pack d v).length) false)
    (m := List.replicate (D - (pack d w).length) false)
  change f v = f w
  apply List.ext_get ((hl v hv).trans (hl w hw).symm)
  intro i hi hi'
  have hh := congrFun h ⟨i, by rw [← hl v hv]; exact hi⟩
  change (f v)[i]?.getD false = (f w)[i]?.getD false at hh
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using hh

def val (z : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ j, a j * z j
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by simp [mul_assoc, Finset.mul_sum]

def realVec (a : Fin d → ℤ) : Fin d → ℝ := fun i => a i

variable {ι : Type} (a : ι → Fin d → ℤ) (b : ι → ℝ)

def feasible (z : Fin d → ℝ) : Prop := ∀ i, b i ≤ val z (realVec (a i))

def active (z : Fin d → ℝ) : Set ι := {i | b i = val z (realVec (a i))}

private lemma certificate (x : Fin d → ℝ) (s : ℕ) (ha : ∀ i, radius (a i) ≤ s) :
    ∃ c : Fin d → ℤ, radius c ≤ d*s ∧
      ∀ y, feasible a b y → val x (realVec c) ≤ val y (realVec c) ∧
       (val x (realVec c) = val y (realVec c) → active a b x ⊆ active a b y) := by
  classical
  let v : (active a b x) → Fin d → ℝ := fun i => realVec (a i.val)
  obtain ⟨κ, g, _, hspan, hlin⟩ := exists_linearIndependent' ℝ v
  letI : Finite κ := hlin.finite
  letI := Fintype.ofFinite κ
  have hc := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin] at hc
  let u : κ → Fin d → ℤ := fun i => a (g i).val
  let c := ∑ i, u i
  have cast : realVec c = ∑ i, (v ∘ g) i := by
    funext j
    simp [c, realVec, v, u, Finset.sum_apply]
  refine ⟨c, ?_, ?_⟩
  · have htri (j : Fin d) : (c j).natAbs ≤ ∑ i, (u i j).natAbs := by
      simp only [c, Finset.sum_apply]
      have h := Finset.abs_sum_le_sum_abs (fun i => u i j) Finset.univ
      apply Int.ofNat_le.mp
      simpa only [Int.natCast_natAbs, Nat.cast_sum] using h
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => htri j)) ?_
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : κ, s := Finset.sum_le_sum (fun i _ => ha (g i).val)
      _ = Fintype.card κ * s := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  · intro y hy
    let L := val y - val x
    have hn (i : κ) : 0 ≤ L ((v ∘ g) i) := by
      change 0 ≤ val y (realVec (a (g i).val)) - val x (realVec (a (g i).val))
      apply sub_nonneg.mpr
      have he : b (g i).val = val x (realVec (a (g i).val)) := (g i).property
      exact he ▸ hy (g i).val
    have hs : val y (realVec c) - val x (realVec c) = ∑ i, L ((v ∘ g) i) := by
      change L (realVec c) = _
      rw [cast, map_sum]
    refine ⟨sub_nonneg.mp (hs.symm ▸ Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)), ?_⟩
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => hn i)).mp (hs.symm.trans (sub_eq_zero.mpr he.symm))
    have hk : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker L := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      exact hz j (Finset.mem_univ j)
    intro i hi
    have hi' : L (realVec (a i)) = 0 :=
      hk (Submodule.subset_span (show realVec (a i) ∈ Set.range v from ⟨⟨i, hi⟩, rfl⟩))
    exact (show b i = val x (realVec (a i)) from hi).trans (sub_eq_zero.mp hi').symm

/-- The finite-list case of the sparse face bound. The actual estimate is
2^((s+2)d) for normals with integral coordinates of ℓ¹ norm at most s. -/
theorem sparse_faces [Fintype ι] (s : ℕ) (ha : ∀ i, radius (a i) ≤ s) :
    Set.ncard {A : Set ι | ∃ x, feasible a b x ∧ active a b x = A} ≤ 2^((s+2)*d) := by
  classical
  let S := {A : Set ι | ∃ x, feasible a b x ∧ active a b x = A}
  have hr : ∀ A : S, ∃ x, feasible a b x ∧ active a b x = A.val := fun A => A.property
  choose x hx he using hr
  choose c hc hu using fun A : S => certificate a b (x A) s ha
  let D := (s+2)*d
  let f : S → Fin D → Bool := fun A => bits D (c A)
  have hb (A : S) : radius (c A) + 2*d ≤ D := by
    dsimp [D]
    rw [Nat.add_mul, Nat.mul_comm s d]
    exact Nat.add_le_add_right (hc A) _
  have hf : Function.Injective f := by
    intro A B h
    have h' := bits_injective D (hb A) (hb B) h
    have h1 := hu A (x B) (hx B)
    have h2 := hu B (x A) (hx A)
    rw [h'] at h1
    have heq := le_antisymm h1.1 h2.1
    apply Subtype.ext
    rw [← he A, ← he B]
    exact Set.Subset.antisymm (h1.2 heq) (h2.2 heq.symm)
  have hcard := Fintype.card_le_of_injective f hf
  change Nat.card S ≤ _
  rw [Nat.card_eq_fintype_card]
  simpa [D, Fintype.card_fun] using hcard

theorem lemma_9_3 [Fintype ι] (ha : ∀ i, radius (a i) ≤ 3) :
    Set.ncard {A : Set ι | ∃ x, feasible a b x ∧ active a b x = A} ≤ 2^(8*d) :=
  (sparse_faces a b 3 ha).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right d (by decide : 3+2 ≤ 8)))

end
end TensorLimits.Faces
