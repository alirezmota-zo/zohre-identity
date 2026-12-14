import Geometry.ErrorMinorTensor

/-! The determinant reduction at the beginning of Theorem 5.1.
The proof takes a rank witness of the error, and charges its squared
determinant against the entire squared error budget. -/
noncomputable section
namespace TensorLimits.ErrorMinor
open Finset Matrix
open scoped Classical

variable {ι κ F : Type} [Fintype ι] [Fintype κ] [Field F] {b M h j : ℕ}

def energy (E : Matrix ι κ ℚ) := ∑ i, ∑ k, (E i k : ℝ)^2

theorem minor_energy (E : Matrix ι κ ℚ) (f : Fin j → ι) (g : Fin j → κ)
    (hn : (E.submatrix f g).det ≠ 0) :
    |((E.submatrix f g).det : ℝ)| ≤ Real.sqrt (energy E)^j := by
  have hg : Function.Injective g := by
    intro a b hab
    by_contra h
    exact hn (det_zero_of_column_eq h (fun i => by simp [hab]))
  let R := (E.submatrix f g).map (Rat.castHom ℝ)
  have hd : ((E.submatrix f g).det : ℝ) = R.det := (Rat.castHom ℝ).map_det _
  rw [hd]
  apply LocalSelection.hadamard_rows _ (Real.sqrt_nonneg _)
  intro i
  rw [Real.sq_sqrt (by unfold energy; positivity)]
  have hrow : ∑ k, (E (f i) k : ℝ)^2 ≤ energy E :=
    single_le_sum (f:=fun i => ∑ k, (E i k : ℝ)^2)
      (fun _ _ => by positivity) (mem_univ (f i))
  change ∑ k, (E (f i) (g k) : ℝ)*(E (f i) (g k) : ℝ) ≤ _
  simp only [← sq]
  apply le_trans _ hrow
  rw [← sum_image (f:=fun k => (E (f i) k : ℝ)^2) (g:=g) hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem weighted_rank (A : Matrix ι κ ℤ) (Z : Matrix ι κ ℚ)
    (hz : OnGrid b Z) (hr : rowRank Z ≤ M)
    (he : energy (embed A - Z) ≤ 1/(2:ℝ)^h) :
    h * rowRank (embed A - Z) ≤ 2*(b*M) := by
  let E := embed A - Z
  let t := rowRank E
  by_contra! hn
  obtain ⟨f,g,hd⟩ := rank_minor E (le_refl t)
  obtain ⟨z,hz'⟩ := clear_det (A.submatrix f g) (Z.submatrix f g)
    (fun i k => hz (f i) (g k)) ((submatrix_rank Z f g).trans hr)
  change (2:ℚ)^(b*M) * (E.submatrix f g).det = z at hz'
  have hze : (2:ℝ)^(b*M)*((E.submatrix f g).det : ℝ) = z := by
    have hcast := congrArg (fun x : ℚ => (x:ℝ)) hz'
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast] using hcast
  have hlt : (2:ℝ)^(b*M) * Real.sqrt (energy E)^t < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    have hp : 0 ≤ energy E := by unfold energy; positivity
    rw [one_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (b*M),Nat.mul_comm t 2,
      pow_mul (Real.sqrt _),Real.sq_sqrt hp]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he t) (by positivity))
    rw [one_div,inv_pow,← div_eq_mul_inv,← pow_mul,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) hn
  have ha : |(z:ℝ)| < 1 := by
    rw [← hze,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(b*M))]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (minor_energy E f g hd) (by positivity)) hlt
  have hz0 : z = 0 := by
    have hh : |z| < 1 := by exact_mod_cast ha
    obtain ⟨hl,hu⟩ := abs_lt.mp hh
    omega
  rw [hz0,Int.cast_zero] at hz'
  exact hd ((mul_eq_zero.mp hz').resolve_left (by positivity))

variable {α δ : Type} [Fintype α] [Fintype δ]

omit [Fintype α] [Fintype δ] in
lemma joined_injective (S : δ → Prop) :
    Function.Injective (fun z : ({i // S i} → α) × ({i // ¬ S i} → α) =>
      join S z.1 z.2) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  apply Prod.ext
  · funext i
    simpa [join,i.property] using congrFun h i.val
  · funext i
    simpa [join,i.property] using congrFun h i.val

lemma flatten_energy (E : (δ → α) → ℚ) (S : δ → Prop) :
    energy (flatten S E) ≤ ∑ a, (E a : ℝ)^2 := by
  let f := fun z : ({i // S i} → α) × ({i // ¬ S i} → α) => join S z.1 z.2
  calc
    energy (flatten S E) = ∑ z, (E (f z) : ℝ)^2 := by
      rw [Fintype.sum_prod_type];rfl
    _ = ∑ a ∈ univ.image f, (E a : ℝ)^2 :=
      (sum_image (f:=fun a => (E a : ℝ)^2) (g:=f) (joined_injective S).injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- D is the number of entries, h the tolerance exponent.
In the coupled case D = 2^(kn) and h = q + kn. -/
def RMS (T : (δ → α) → ℤ) (w : ℤ) (h b M : ℕ) :=
  ∃ (Z : (δ → α) → ℚ) (g : (δ → α) → ℤ), Border Z M ∧
    (∀ a, ∃ z : ℤ, (2:ℚ)^b * Z a = z) ∧
    ∑ a, ((T a:ℝ) - (Z a:ℝ) - (w:ℝ)*g a)^2 ≤
      (Fintype.card (δ → α):ℝ) / ((2:ℝ)^h)^2

theorem theorem_5_1_cuts {T : (δ → α) → ℤ} {w : ℤ} {B : ℝ} (ha : RMS T w h b M)
    (hh : 0 < h) (hd : Fintype.card (δ → α) ≤ 2^h)
    (hc : (M:ℝ)*(1 + (b:ℝ)/h) ≤ B) (F : Type) [Field F] (hw : (w:F) = 0)
    (S : δ → Prop) : (cutDimension T F S : ℝ) ≤ 2*B := by
  obtain ⟨Z,g,hz,hg,he⟩ := ha
  let A := liftTable (flatten S T) (flatten S g) w
  let E := fun a => (((T a - w*g a:ℤ):ℚ) - Z a)
  have hE : embed A - flatten S Z = flatten S E := by ext; rfl
  have hu : energy (embed A - flatten S Z) ≤ 1/(2:ℝ)^h := by
    rw [hE]
    apply (flatten_energy E S).trans
    have hd' : (Fintype.card (δ → α):ℝ) ≤ 2^h := by exact_mod_cast hd
    calc
      ∑ a, (E a:ℝ)^2 = ∑ a, ((T a:ℝ) - (Z a:ℝ) - (w:ℝ)*g a)^2 := by
        apply sum_congr rfl
        intro i _
        simp only [E,Rat.cast_sub,Rat.cast_intCast,Rat.cast_mul,Int.cast_sub,Int.cast_mul]
        ring
      _ ≤ _ := by
        apply he.trans
        rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,sq]
        exact mul_le_mul_of_nonneg_right hd' (by positivity)
  have hv := border_cut Z hz S
  have ht := weighted_rank A (flatten S Z) (fun x y => hg (join S x y)) hv hu
  let t := rowRank (embed A - flatten S Z)
  have hq : (h:ℝ) * t ≤ 2*((b:ℝ)*M) := by exact_mod_cast ht
  have hcut : cutDimension T F S ≤ M+t := by
    apply (rank_lift _ (flatten S g) hw).trans
    have hc' := (rank_add (flatten S Z) (embed A - flatten S Z)).trans
      (Nat.add_le_add hv (le_refl t))
    rwa [add_sub_cancel] at hc'
  apply (Nat.cast_le.mpr hcut).trans
  rw [Nat.cast_add]
  have h₁ : (t:ℝ) ≤ 2*((b:ℝ)*M)/h := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [mul_add,mul_one,← mul_div_assoc] at hc
  rw [mul_comm (b:ℝ),mul_div_assoc] at h₁
  linarith [Nat.cast_nonneg (α:=ℝ) M]

end TensorLimits.ErrorMinor
