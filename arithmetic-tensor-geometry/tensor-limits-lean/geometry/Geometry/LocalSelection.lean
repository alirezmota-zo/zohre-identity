import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-! Simultaneous index bound in Lemma 8.3 by descent on the gcd of
maximal minors. No factorisation and no enumeration of primes are needed. -/
noncomputable section
namespace TensorLimits.LocalSelection
open Finset Matrix
open scoped Classical
variable {J : Type} [Fintype J] {r : ℕ}

def bases (S : Finset J) (r : ℕ) : Finset (Fin r → J) :=
  univ.filter fun f => ∀ i, f i ∈ S

lemma mem_bases {S : Finset J} {f : Fin r → J} :
    f ∈ bases S r ↔ ∀ i, f i ∈ S := by simp [bases]

def divisor (d : (Fin r → J) → ℕ) (S : Finset J) :=
  (bases S r).gcd d

lemma anti (d : (Fin r → J) → ℕ) {S T : Finset J} (h : S ⊆ T) :
    divisor d T ∣ divisor d S :=
  dvd_gcd fun _ hf => gcd_dvd (mem_bases.mpr (fun i => h (mem_bases.mp hf i)))

/-- Each strict change pays for one insertion by halving the gcd. -/
theorem stable (d : (Fin r → J) → ℕ) (f : Fin r → J) (hf : 0 < d f) :
    ∃ S : Finset J, 2^S.card ≤ 2^r * d f ∧ 0 < divisor d S ∧
      ∀ j, divisor d S = divisor d (insert j S) := by
  let U := (univ : Finset (Fin r)).image f
  have hU : f ∈ bases U r := mem_bases.mpr (fun i => mem_image_of_mem _ (mem_univ i))
  have hp (S : Finset J) (h : U ⊆ S) : 0 < divisor d S :=
    Nat.pos_of_dvd_of_pos ((anti d h).trans (gcd_dvd hU)) hf
  let G := (univ : Finset (Finset J)).filter fun S =>
    U ⊆ S ∧ 2^S.card * divisor d S ≤ 2^r * d f
  have hn : G.Nonempty := by
    refine ⟨U,mem_filter.mpr ⟨mem_univ _,Subset.rfl,?_⟩⟩
    have hu : U.card ≤ r := card_image_le.trans (by simp)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu)
      (Nat.le_of_dvd hf (gcd_dvd hU))
  obtain ⟨S,hS,hmin⟩ := exists_min_image G (divisor d) hn
  obtain ⟨hu,hw⟩ := (mem_filter.mp hS).2
  have hs := hp S hu
  refine ⟨S,(Nat.le_mul_of_pos_right _ hs).trans hw,hs,?_⟩
  intro j
  have hi := subset_insert j S
  have ht := hp _ (hu.trans hi)
  have hd := anti d hi
  by_contra hne
  have hhalf : divisor d (insert j S) * 2 ≤ divisor d S := by
    obtain ⟨k,hk⟩ := hd
    rw [hk] at hne ⊢
    exact Nat.mul_le_mul_left _ (show 2 ≤ k by
      rcases k with _|_|k
      · simp [hk] at hs
      · simp at hne
      · omega)
  have hg : insert j S ∈ G := by
    refine mem_filter.mpr ⟨mem_univ _,hu.trans hi,le_trans ?_ hw⟩
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) (card_insert_le j S)))
    rw [pow_succ,mul_assoc,mul_comm 2 (divisor d _)]
    exact Nat.mul_le_mul_left _ hhalf
  have := hmin (insert j S) hg
  omega

lemma choose_unit (d : (Fin r → J) → ℕ) (S : Finset J) (hs : 0 < divisor d S)
    (p : ℕ) (hp : 2 ≤ p) :
    ∃ f ∈ bases S r, ¬ (divisor d S * p) ∣ d f := by
  by_contra! he
  have h : (divisor d S * p) ∣ divisor d S := dvd_gcd he
  have hm := Nat.le_of_dvd hs h
  have := Nat.mul_le_mul_left (divisor d S) hp
  omega

def mat (A : Matrix (Fin r) J ℤ) (f : Fin r → J) := A.submatrix id f
def minor (A : Matrix (Fin r) J ℤ) (f : Fin r → J) := (mat A f).det.natAbs

omit [Fintype J] in
theorem replacement (A : Matrix (Fin r) J ℤ) (f : Fin r → J) (j : J) (i : Fin r) :
    cramer (mat A f) (fun a => A a j) i =
    (mat A (Function.update f i j)).det := by
  rw [cramer_apply]
  congr 1
  ext a b
  simp only [updateCol_apply, mat, submatrix_apply,id_eq]
  by_cases hb : b = i
  · subst b; simp
  · simp [hb]

lemma abs_dvd {x : ℤ} {a : ℕ} : a ∣ x.natAbs ↔ (a:ℤ) ∣ x := by
  rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs]

/-- All columns use one common denominator u with p ∤ u.
The nonzero pivot determinant gives independence. -/
def SpansAt {ι : Type} (A : Matrix ι J ℤ) (f : Fin r → J) (p : ℕ) :=
  ∃ u : ℤ, ¬ (p:ℤ) ∣ u ∧ ∀ j, ∃ c : Fin r → ℤ,
    (A.submatrix id f) *ᵥ c = u • (fun a => A a j)

theorem simultaneous (A : Matrix (Fin r) J ℤ) (f₀ : Fin r → J)
    (h₀ : (mat A f₀).det ≠ 0) :
    ∃ S : Finset J, 2^S.card ≤ 2^r * minor A f₀ ∧
      ∀ p : ℕ, 2 ≤ p → ∃ f ∈ bases S r, (mat A f).det ≠ 0 ∧ SpansAt A f p := by
  obtain ⟨S,hsize,hg,hstab⟩ := stable (minor A) f₀ (Int.natAbs_pos.mpr h₀)
  refine ⟨S,hsize,?_⟩
  intro p hp
  let g := divisor (minor A) S
  have hg' : (g:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  obtain ⟨f,hf,hn⟩ := choose_unit (minor A) S hg p hp
  have hd : g ∣ minor A f := gcd_dvd hf
  obtain ⟨u,hu⟩ := abs_dvd.mp hd
  have hbad : ¬ ((g:ℤ) * p) ∣ (mat A f).det := by
    rw [← Nat.cast_mul,← abs_dvd]
    exact hn
  refine ⟨f,hf,fun h => hbad (by rw [h]; exact dvd_zero _),u,?_,?_⟩
  · rintro ⟨x,hx⟩
    exact hbad ⟨x,by rw [hu,hx,mul_assoc]⟩
  intro j
  let v := fun a => A a j
  have hw (i : Fin r) : (g:ℤ) ∣ cramer (mat A f) v i := by
    rw [replacement A f j i,← abs_dvd]
    change divisor (minor A) S ∣ minor A (Function.update f i j)
    rw [hstab j]
    apply gcd_dvd
    apply mem_bases.mpr
    intro k
    by_cases hk : k = i
    · subst k; simp
    · rw [Function.update_of_ne hk]
      exact mem_insert_of_mem (mem_bases.mp hf k)
  choose c hc using hw
  have hC : cramer (mat A f) v = (g:ℤ) • c := funext hc
  have eq := mulVec_cramer (mat A f) v
  rw [hC,mulVec_smul,hu,SemigroupAction.mul_smul] at eq
  refine ⟨c,?_⟩
  funext a
  exact mul_left_cancel₀ hg' (congrFun eq a)

end TensorLimits.LocalSelection
