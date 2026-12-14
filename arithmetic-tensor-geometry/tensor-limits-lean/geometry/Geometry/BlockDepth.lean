import Geometry.PivotGap

/-! # A large invertible local block from a shallow minor

Maximise the integer reward D times the order minus the valuation
of a minor. The order is large. Cramer's rule bounds pivot exchange
ratios, and comparison with the preceding order controls the inverse.
This replaces elementary divisor theory over the local ring. -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset
open scoped Classical

variable {s t k r a d : ℕ} {ι κ : Type}

theorem local_ratio {x y : ℚ} (hx : Deep a x) (hy : ¬ Deep (a+1) y) : Local (x/y) := by
  have hp : LocalRatios.Prime 2 := by
    refine ⟨by decide,?_⟩
    intro u v huv
    by_cases h : 2 ∣ u
    · exact Or.inl h
    right
    have hm : u%2 = 1 := by omega
    have hg := Int.emod_eq_zero_of_dvd huv
    rw [Int.mul_emod, hm] at hg
    omega
  rcases LocalRatios.integral_or_inverse hp (x/y) with h|⟨v,hv,he⟩
  · exact Normalize.local_iff.mpr h
  have h' : x * (2*v) = y := by
    have ht : (x/y)*(2*v) = 1 := by simpa using he
    rw [div_mul_eq_mul_div] at ht
    exact div_eq_one_iff_eq (by intro hy'; exact hy (hy' ▸ deep_zero _)) |>.mp ht
  obtain ⟨u,hu,h⟩ := hx
  exact (hy ⟨u*v,hu.mul (Normalize.local_iff.mpr hv),by rw [← h',h,pow_succ]; ring⟩).elim

theorem MatLocal.det_local {M : Matrix (Fin k) (Fin k) ℚ} (h : MatLocal M) : Local M.det := by
  rw [det_apply']
  have hp (σ : Equiv.Perm (Fin k)) (u : Finset (Fin k)) : Local (∏ i ∈ u, M (σ i) i) := by
    induction u using Finset.induction_on with
    | empty => rw [prod_empty]; exact Local.one
    | insert i u hi ih => rw [prod_insert hi]; exact (h _ _).mul ih
  induction (univ : Finset (Equiv.Perm (Fin k))) using Finset.induction_on with
  | empty => rw [sum_empty]; exact Local.zero
  | insert σ u hσ ih => rw [sum_insert hσ]; exact ((Local.int _).mul (hp σ _)).add ih

def Reward (A : Matrix (Fin s) (Fin t) ℚ) (D v : ℕ) :=
  ∃ k ≤ s, v ≤ D*k ∧ ∃ (f : Fin k → Fin s) (g : Fin k → Fin t),
    ¬ Deep (D*k-v+1) (A.submatrix f g).det

theorem reward_deep {A : Matrix (Fin s) (Fin t) ℚ} (hA : MatLocal A) {D v : ℕ}
    (h : ¬Reward A D (v+1)) (hk : k ≤ s) (f : Fin k → Fin s) (g : Fin k → Fin t) :
    Deep (D*k-v) (A.submatrix f g).det := by
  by_cases hv : v+1 ≤ D*k
  · by_contra hb
    exact h ⟨k,hk,hv,f,g,by rwa [show D*k-(v+1)+1 = D*k-v by omega]⟩
  · rw [show D*k-v = 0 by omega]
    have hl : MatLocal (A.submatrix f g) := fun i j => hA _ _
    exact ⟨_,hl.det_local,by simp⟩

theorem local_inverse {A : Matrix (Fin s) (Fin t) ℚ} (hA : MatLocal A) {D v : ℕ}
    (h : ¬Reward A D (v+1)) (hk : k ≤ s) (f : Fin k → Fin s) (g : Fin k → Fin t)
    (hd : ¬ Deep (D*k-v+1) (A.submatrix f g).det) :
    MatLocal ((2:ℚ)^D • (A.submatrix f g)⁻¹) := by
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ k =>
    intro i j
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,adjugate_fin_succ_eq_det_submatrix,submatrix_submatrix]
    let x := (A.submatrix (f ∘ j.succAbove) (g ∘ i.succAbove)).det
    have hx : Deep (D*k-v) x := reward_deep hA h (by omega) _ _
    have hy : Deep (D*(k+1)-v) ((2:ℚ)^D*x) := by
      obtain ⟨u,hu,hx⟩ := hx
      have hm : Deep (D+(D*k-v)) ((2:ℚ)^D*x) := ⟨u,hu,by rw [hx,pow_add,mul_assoc]⟩
      exact hm.weaken (by rw [Nat.mul_succ]; omega)
    have hsign : Local ((-1:ℚ)^((j:ℕ)+(i:ℕ))) := Local.pow (by simpa using Local.int (-1)) _
    have hh := hsign.mul (local_ratio hy hd)
    unfold x at hh
    rw [div_eq_mul_inv] at hh
    convert hh using 1
    ring

theorem local_columns {A : Matrix (Fin s) (Fin t) ℚ} (hA : MatLocal A) {D v : ℕ}
    (h : ¬Reward A D (v+1)) (hk : k ≤ s) (f : Fin k → Fin s) (g : Fin k → Fin t)
    (hd : ¬ Deep (D*k-v+1) (A.submatrix f g).det) :
    MatLocal ((A.submatrix id g) * (A.submatrix f g)⁻¹) := by
  let Y := A.submatrix f g
  have hn : IsUnit Y.det := isUnit_iff_ne_zero.mpr (by
    intro he; apply hd; change Deep _ Y.det; rw [he]; exact deep_zero _)
  intro i j
  have hc := congrFun (Y.det_smul_inv_vecMul_eq_cramer_transpose (fun u => A i (g u)) hn) j
  rw [Matrix.cramer_apply] at hc
  have hh : Yᵀ.updateCol j (fun u => A i (g u)) =
      (A.submatrix (Function.update f j i) g)ᵀ := by
    ext u w
    by_cases he : w = j <;> simp [he,Y]
  rw [hh,det_transpose] at hc
  have hl := local_ratio (reward_deep hA h hk (Function.update f j i) g) hd
  rw [← hc,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hn.ne_zero] at hl
  exact hl

theorem extract_block {A : Matrix (Fin s) (Fin t) ℚ} (hA : MatLocal A)
    (hr : r ≤ s) (f : Fin r → Fin s) (g : Fin r → Fin t)
    (hd : ¬ Deep (a*r+1) (A.submatrix f g).det) :
    ∃ k : ℕ, r ≤ 2*k ∧ k ≤ s ∧ ∃ (i : Fin k → Fin s) (j : Fin k → Fin t),
      IsUnit (A.submatrix i j).det ∧
      MatLocal ((2:ℚ)^(2*(a+1)) • (A.submatrix i j)⁻¹) ∧
      MatLocal ((A.submatrix id j) * (A.submatrix i j)⁻¹) := by
  let D := 2*(a+1)
  let U := (range (D*s+1)).filter (Reward A D)
  have hv : D*r-a*r ∈ U := by
    have h₁ : a*r ≤ D*r := Nat.mul_le_mul_right _ (by unfold D;omega)
    have h₂ := Nat.mul_le_mul_left D hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),r,hr,by omega,f,g,by rwa [show D*r-(D*r-a*r) = a*r by omega]⟩
  have hu : U.Nonempty := ⟨_,hv⟩
  let v := U.max' hu
  have hv' : D*r-a*r ≤ v := le_max' _ _ hv
  obtain ⟨k,hk,hv₀,i,j,hij⟩ := (mem_filter.mp (U.max'_mem hu)).2
  have h : ¬ Reward A D (v+1) := by
    intro hh
    have hh' := hh
    obtain ⟨b,hb,hb',_⟩ := hh'
    have hbs := Nat.mul_le_mul_left D hb
    have hm : v+1 ≤ v := le_max' U _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩)
    omega
  refine ⟨k,?_,hk,i,j,?_,local_inverse hA h hk i j hij, local_columns hA h hk i j hij⟩
  · have hn : D*r ≤ D*k + a*r := by change v ≤ D*k at hv₀; omega
    unfold D at hn
    by_contra! he
    nlinarith
  · apply isUnit_iff_ne_zero.mpr
    intro he
    apply hij
    rw [he]
    exact deep_zero _

end TensorLimits.Interpolation
