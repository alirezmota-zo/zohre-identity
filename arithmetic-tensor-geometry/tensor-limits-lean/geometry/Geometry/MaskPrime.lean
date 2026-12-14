import Geometry.RatioModules

/-! Encoding one projected integer word at a prime power. A single
fixed set of pivot rows suffices for every integral representative of
the projected module, even when the lift to the rational image varies. -/
noncomputable section
namespace TensorLimits.MaskPrime
open TensorLimits.LocalRatios TensorLimits.RatioPivot
open scoped Classical
variable {r s p a : ℕ} {X : Type}

private theorem cancel_denom {q d u : ℤ} (hp : LocalRatios.Prime q)
    (hd : ¬ q ∣ d) (h : q^a ∣ u*d) : q^a ∣ u := by
  induction a generalizing u with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ a ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨t,ht⟩ := h
    rw [mul_assoc q] at ht
    obtain ⟨v,hv⟩ := (hp.split (show q ∣ u*d from ⟨_,ht⟩)).resolve_right hd
    rw [hv,mul_assoc] at ht
    have hq : q ≠ 0 := by have := hp.gt; omega
    obtain ⟨w,hw⟩ := ih (u:=v) ⟨t,mul_left_cancel₀ hq ht⟩
    exact ⟨w,by rw [hv,hw,mul_assoc]⟩

theorem integer_cong (hp : p.Prime) (i j : ℤ) :
    Cong (p:ℤ) a (i : ℚ) (j : ℚ) ↔ (↑(p^a) : ℤ) ∣ i-j := by
  rw [Nat.cast_pow]
  constructor
  · rintro ⟨t,⟨n,d,hd,he⟩,h⟩
    apply cancel_denom (RatioEncoding.local_prime hp) hd
    refine ⟨n,?_⟩
    apply Rat.intCast_inj.mp
    rw [Int.cast_mul,Int.cast_mul,Int.cast_sub,Int.cast_pow,h,mul_assoc,he]
  · rintro ⟨n,hn⟩
    refine ⟨n,Integral.int (RatioEncoding.local_prime hp) n,?_⟩
    rw [← Int.cast_sub,hn,Int.cast_mul,Int.cast_pow]

private lemma swap (x y : Fin r → ℚ) (js : List (Fin r)) :
    linear x y js = linear y x js := by
  induction js with
  | nil => rfl
  | cons i is ih => rw [linear,linear,mul_comm (x i),ih]

/-- Every projected module has at most (p^a)^s distinct integer residue
words. The code records the residues of the k ≤ s selected rows. -/
theorem encode (hp : p.Prime) (A : Matrix (Fin r) (Fin s) ℚ)
    (I : Finset (Fin r)) (v : X → ↥I → ℤ)
    (hv : ∀ x, RatioModules.projected p a A I (fun i => (v x i : ℚ))) :
    ∃ code : X → Fin ((p^a)^s),
      ∀ x y, code x = code y → ∀ i, (↑(p^a) : ℤ) ∣ v x i - v y i := by
  have hP := RatioEncoding.local_prime hp
  obtain ⟨k,u,w,_,hu,hf,hd⟩ := select hP A I
  have hk : k ≤ s := by
    have hi : Function.Injective w := by
      intro i j he
      by_contra hij
      apply hu
      apply Matrix.det_zero_of_column_eq hij
      intro l
      simp [sub,he]
    simpa using Fintype.card_le_of_injective _ hi
  have hn : 0 < p^a := Nat.pow_pos hp.pos
  have hn' : (0:ℤ) < ↑(p^a) := by exact_mod_cast hn
  have hb : Fintype.card (Fin k → Fin (p^a)) ≤ Fintype.card (Fin ((p^a)^s)) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Nat.pow_le_pow_right hn hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hb
  let res (z : ℤ) : Fin (p^a) :=
    ⟨(z % ↑(p^a)).toNat,by have := Int.emod_lt_of_pos z hn'; omega⟩
  refine ⟨fun x => e (fun j => res (v x (u j))),?_⟩
  intro x y hxy i
  have he (j : Fin k) : Cong (p:ℤ) a (v x (u j) : ℚ) (v y (u j) : ℚ) := by
    apply (integer_cong hp _ _).mpr
    have h := congrArg Fin.val (congrFun (e.injective hxy) j)
    dsimp only [res] at h
    have hm : v x (u j) % ↑(p^a) = v y (u j) % ↑(p^a) := by
      have := Int.emod_nonneg (v x (u j)) hn'.ne'
      have := Int.emod_nonneg (v y (u j)) hn'.ne'
      omega
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,hm,sub_self,Int.zero_emod]
  obtain ⟨b,hb,_,hx⟩ := hv x
  obtain ⟨c,hc,_,hy⟩ := hv y
  apply (integer_cong hp _ _).mp
  apply (hx i).symm.trans hP
  refine Cong.trans hP ?_ (hy i)
  have ht := pivots A u w hu hf
  rw [ht.rows b hb i,ht.rows c hc i,swap (coeff A u w i),swap (coeff A u w i)]
  exact linear_cong hP _ _ _ _ (fun j =>
    (hx (u j)).trans hP ((he j).trans hP (hy (u j)).symm))
    (fun j => hd (Function.update u j i))

end TensorLimits.MaskPrime
