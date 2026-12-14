import Geometry.BlockDepth

/-! # A certified block for each hereditary binary submatrix

We bound the determinant by the number of permutations, with no
Hadamard inequality. A factor of two in the local depth suffices. -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset Module
open scoped Classical

variable {s t k r a d : ℕ} {ι κ : Type}

def colDim [Fintype κ] (M : Matrix ι κ ℚ) :=
  finrank ℚ (Submodule.span ℚ (Set.range M.col))

theorem rank_witness (A : Matrix (Fin s) (Fin t) ℚ) :
    ∃ (L : Matrix (Fin (colDim A)) (Fin s) ℚ) (R : Matrix (Fin t) (Fin (colDim A)) ℚ),
      L*A*R = 1 := by
  unfold colDim
  rw [← Matrix.range_mulVecLin]
  let F := A.mulVecLin
  let W := LinearMap.range F
  let E := (finBasis ℚ W).equivFun
  obtain ⟨g,hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨f,hf⟩ := W.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  refine ⟨LinearMap.toMatrix' (E.toLinearMap.comp f),LinearMap.toMatrix' (g.comp E.symm.toLinearMap),?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_mul,toLin'_mul,toLin'_toMatrix',toLin'_toMatrix',toLin'_one]
  apply LinearMap.ext
  intro x
  have he : F (g (E.symm x)) = W.subtype (E.symm x) :=
    congrArg W.subtype (LinearMap.congr_fun hg (E.symm x))
  change E (f (F (g (E.symm x)))) = x
  rw [he,show f (W.subtype (E.symm x)) = E.symm x from LinearMap.congr_fun hf _]
  exact E.apply_symm_apply _

theorem rank_minor (A : Matrix (Fin s) (Fin t) ℚ) :
    ∃ (f : Fin (colDim A) → Fin s) (g : Fin (colDim A) → Fin t),
      (A.submatrix f g).det ≠ 0 := by
  obtain ⟨L,R,h⟩ := rank_witness A
  have he : ∃ g : Fin (colDim A) → Fin t, ((L*A).submatrix id g).det ≠ 0 := by
    by_contra! hh
    have h' := expand_det (L*A) R
    rw [h,det_one] at h'
    simp [hh] at h'
  obtain ⟨g,hg⟩ := he
  have hm : (L*A).submatrix id g = L*(A.submatrix id g) := rfl
  rw [hm,← det_transpose,transpose_mul,expand_det] at hg
  by_contra! hb
  have hh (f : Fin (colDim A) → Fin s) :
      ((A.submatrix id g)ᵀ.submatrix id f).det = 0 := by
    rw [←det_transpose]
    exact hb f g
  simp only [hh,mul_zero,Finset.sum_const_zero] at hg
  exact hg rfl

def Binary (M : Matrix ι κ ℚ) := ∀ i j, M i j = 0 ∨ M i j = 1

lemma Binary.isLocal {M : Matrix ι κ ℚ} (h : Binary M) : MatLocal M := by
  intro i j
  rcases h i j with h|h
  · rw [h]; exact Local.zero
  · rw [h]; exact Local.one

theorem det_bound (A : Matrix (Fin k) (Fin k) ℤ) (h : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ (k.factorial:ℤ) := by
  rw [det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have ht (σ : Equiv.Perm (Fin k)) : |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i| ≤ 1 := by
    rw [abs_mul,Finset.abs_prod]
    have hs : |(↑(Equiv.Perm.sign σ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh|hh <;> simp [hh]
    rw [hs,one_mul]
    simpa using prod_le_prod (s:=univ) (f:=fun i => |A (σ i) i|) (g:=fun _ => (1:ℤ))
      (fun _ _ => abs_nonneg _) (fun i _ => h _ _)
  apply le_trans (Finset.sum_le_sum (fun i _ => ht i))
  simp [Fintype.card_perm]


theorem binary_shallow (A : Matrix (Fin k) (Fin k) ℚ) (h : Binary A)
    (hne : A.det ≠ 0) (hk : k ≤ 2^a) : ¬Deep (a*k+1) A.det := by
  let B := Matrix.of (fun i j : Fin k => if A i j = 1 then (1:ℤ) else 0)
  have hB : ∀ i j, |B i j| ≤ 1 := by
    intro i j
    simp only [B,of_apply]; split <;> simp
  have he : (B.det:ℚ) = A.det := by
    have hh := (Int.castRingHom ℚ).map_det B
    convert hh using 1
    apply congrArg Matrix.det
    ext i j
    rcases h i j with hz|hz <;> simp [B,hz]
  have hb := det_bound B hB
  have hb' : B.det.natAbs ≤ 2^(a*k) := by
    apply le_trans (b:=k.factorial)
    · exact_mod_cast (show (B.det.natAbs:ℤ) ≤ k.factorial by simpa using hb)
    · rw [pow_mul]
      exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk _)
  have hn : B.det ≠ 0 := by intro hh; apply hne; rw [←he,hh,Int.cast_zero]
  obtain ⟨u,hu,hu'⟩ := small_den (a*k) _ hn hb'
  rw [← he]
  intro hd
  have hh := hd.scale hu
  rw [mul_comm u,hu'] at hh
  obtain ⟨y,hy,hy'⟩ := hh
  rw [pow_succ,mul_assoc] at hy'
  have hp : (1:ℚ) = 2*y := mul_left_cancel₀ (by positivity : (2:ℚ)^(a*k) ≠ 0)
    (by simpa only [mul_one] using hy')
  exact unit_odd 0 Local.zero y hy (by simpa using hp)

lemma pick_mul [Fintype ι] (f : Fin k → ι) (A : Matrix ι κ ℚ) :
    rowPicker f * A = A.submatrix f id := by
  ext i j
  simp [rowPicker,Matrix.mul_apply]

lemma mul_pick [Fintype κ] (f : Fin k → κ) (A : Matrix ι κ ℚ) :
    A * (rowPicker f)ᵀ = A.submatrix id f := by
  ext i j
  simp [rowPicker,Matrix.mul_apply]

lemma MatLocal.transp {A : Matrix ι κ ℚ} (h : MatLocal A) : MatLocal Aᵀ := fun i j => h j i

theorem binary_block (A : Matrix (Fin s) (Fin t) ℚ) (h : Binary A)
    (hr : 2*r ≤ colDim A + 1) (ha : s ≤ 2^a) :
    ∃ (L : Matrix (Fin r) (Fin s) ℚ) (U : Matrix (Fin t) (Fin r) ℚ),
      MatLocal L ∧ MatLocal U ∧ L*A*U = (2:ℚ)^(2*(a+1)) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
  obtain ⟨f,g,hfg⟩ := rank_minor A
  have hfi : Function.Injective f := by
    intro i j he
    by_contra h'
    exact hfg (det_zero_of_row_eq h' (by ext; simp [he]))
  have hs : colDim A ≤ s := by simpa using Fintype.card_le_of_injective f hfi
  have hd := binary_shallow _ (show Binary (A.submatrix f g) from fun i j => h _ _) hfg (hs.trans ha)
  obtain ⟨k,hk,_,i,j,hunit,hi,_⟩ := extract_block h.isLocal hs f g hd
  have hrk : r ≤ k := by omega
  let c := Fin.castLE hrk
  let T := (2:ℚ)^(2*(a+1)) • (A.submatrix i j)⁻¹
  refine ⟨rowPicker c * rowPicker i, (rowPicker j)ᵀ * T * (rowPicker c)ᵀ,
    (picker_local c).mul (picker_local i), ((picker_local j).transp.mul hi).mul (picker_local c).transp,?_⟩
  have hm : rowPicker i * A * (rowPicker j)ᵀ * T = (2:ℚ)^(2*(a+1)) • (1 : Matrix (Fin k) (Fin k) ℚ) := by
    rw [pick_mul,mul_pick]
    change A.submatrix i j * ((2:ℚ)^(2*(a+1)) • (A.submatrix i j)⁻¹) = _
    rw [Matrix.mul_smul,Matrix.mul_nonsing_inv _ hunit]

  calc
    _ = rowPicker c * (rowPicker i * A * (rowPicker j)ᵀ * T) * (rowPicker c)ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hm,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,pick_mul]
      congr 1
      ext b w
      simp [rowPicker,c,Matrix.one_apply,(Fin.castLE_injective hrk).eq_iff,eq_comm]

end TensorLimits.Interpolation

/-! # Projecting the residual space after pivoting

The complement of the pivot rows indexes a split projection.
The kernel is generated at controlled depth by the selected columns. -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset
open scoped Classical
variable {s t k r a d : ℕ} {ι κ : Type}

lemma MatLocal.minus {A B : Matrix ι κ ℚ} (h : MatLocal A) (g : MatLocal B) : MatLocal (A-B) := by
  intro i j
  simpa [sub_eq_add_neg] using (h i j).add ((Local.int (-1)).mul (g i j))

lemma MatLocal.powScale {A : Matrix ι κ ℚ} (h : MatLocal A) (d : ℕ) : MatLocal ((2:ℚ)^d • A) :=
  fun i j => (Local.two.pow _).mul (h i j)

lemma local_identity [DecidableEq ι] : MatLocal (1 : Matrix ι ι ℚ) := by
  intro i j
  rw [Matrix.one_apply]; split
  · exact Local.one
  · exact Local.zero

lemma pick_id [Fintype ι] {f : Fin k → ι} (hf : Function.Injective f) :
    rowPicker f * (rowPicker f)ᵀ = 1 := by
  rw [pick_mul]
  ext i j
  simp [rowPicker,Matrix.one_apply,hf.eq_iff,eq_comm]

lemma complement_pick {f : Fin k → Fin s} (hf : Function.Injective f) :
    ∃ g : Fin (s-k) → Fin s, Function.Injective g ∧ (∀ b c, f b ≠ g c) ∧
       ∀ x, (∃ b, f b = x) ∨ ∃ c, g c = x := by
  have hc : Fintype.card ↥(Set.range f)ᶜ = s-k := by
    rw [Fintype.card_compl_set, Fintype.card_fin, ←Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun c => (e c).val, Subtype.val_injective.comp e.injective,
    fun b c he => (e c).property ⟨b,he⟩, ?_⟩
  intro x
  by_cases hx : x ∈ Set.range f
  · exact Or.inl hx
  · exact Or.inr ⟨e.symm ⟨x,hx⟩,by simp⟩


theorem extract_projection {A : Matrix (Fin s) (Fin t) ℚ} (hA : MatLocal A)
    (hr : r ≤ s) (f : Fin r → Fin s) (g : Fin r → Fin t)
    (hd : ¬ Deep (a*r+1) (A.submatrix f g).det) :
    ∃ u : ℕ, u ≤ s ∧ r ≤ 2*(s-u) ∧
      ∃ (P : Matrix (Fin u) (Fin s) ℚ) (Z : Matrix (Fin s) (Fin u) ℚ),
       MatLocal P ∧ MatLocal Z ∧ P*Z=1 ∧
       ∀ ⦃l : ℕ⦄ (W : Matrix (Fin s) (Fin l) ℚ), MatLocal W → P*W=0 →
       ∃ U : Matrix (Fin t) (Fin l) ℚ, MatLocal U ∧ A*U=(2:ℚ)^(2*(a+1)) • W := by
  obtain ⟨k,hk,hks,i,j,hunit,hi,hC⟩ := extract_block hA hr f g hd
  have hii : Function.Injective i := by
    intro x y he
    by_contra h'
    exact hunit.ne_zero (det_zero_of_row_eq h' (by ext; simp [he]))
  obtain ⟨w,hw,hwi,hall⟩ := complement_pick hii
  let L := rowPicker i
  let J := rowPicker w
  let T := (A.submatrix i j)⁻¹
  let C := (A.submatrix id j)*T
  let Q := 1-C*L
  have hQ : MatLocal Q := local_identity.minus (hC.mul (picker_local i))
  have hLC : L*C = 1 := by
    unfold L C
    rw [←Matrix.mul_assoc,pick_mul]
    exact Matrix.mul_nonsing_inv _ hunit
  have hLJ : L*Jᵀ = 0 := by
    unfold L J
    rw [pick_mul]
    ext x y
    simp [rowPicker,(hwi x y).symm]
  refine ⟨s-k,by omega,by omega,J*Q,Jᵀ,(picker_local w).mul hQ,(picker_local w).transp,?_,?_⟩
  · unfold Q
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hLJ,Matrix.mul_zero,sub_zero]
    exact pick_id hw
  intro l W hW hw'
  have hJ : J*(Q*W)=0 := by rwa [←Matrix.mul_assoc]
  have hL : L*(Q*W)=0 := by
    unfold Q
    rw [←Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,hLC,
      Matrix.one_mul,sub_self,Matrix.zero_mul]
  have hh : Q*W = 0 := by
    unfold J at hJ
    unfold L at hL
    rw [pick_mul] at hJ hL
    ext x y
    rcases hall x with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact congrArg (fun A => A z y) hL
    · exact congrArg (fun A => A z y) hJ
  unfold Q at hh
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hh
  refine ⟨(rowPicker j)ᵀ * ((2:ℚ)^(2*(a+1)) • T) * L * W,
    (((picker_local j).transp.mul hi).mul (picker_local i)).mul hW,?_⟩
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,mul_pick,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,← show W = (A.submatrix id j)*T*L*W from hh]

end TensorLimits.Interpolation

/-! # Simultaneous interpolation by successive projection

The list of draws is shared by all matrices. Each draw supplies a new
block of columns. The coefficient matrices in the concatenation have
entries in the local ring. -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset Walsh Isolation
open scoped Classical
variable {s t k r a d l n q B : ℕ} {ι κ : Type}

def drawBlock (V : Matrix (Tag q) (Fin t) ℚ) (w : Draw q (2^B)) :=
  Matrix.of fun z j => diag z (point w) * V z j

lemma local_drawBlock {V : Matrix (Tag q) (Fin t) ℚ} (h : MatLocal V) (w : Draw q (2^B)) :
    MatLocal (drawBlock V w) := by
  intro z j
  refine Local.mul ?_ (h z j)
  unfold diag
  induction (univ : Finset (Fin q)) using Finset.induction_on with
  | empty => rw [prod_empty]; exact Local.one
  | insert i u hi ih =>
    rw [prod_insert hi]
    refine Local.mul ?_ ih
    split
    · exact Local.int _
    · exact Local.one

/-- Membership in the image of the concatenated blocks over the local ring. -/
def BlockImage (V : Matrix (Tag q) (Fin t) ℚ) :
    List (Draw q (2^B)) → Matrix (Tag q) (Fin l) ℚ → Prop
  | [], Y => Y=0
  | w::ws, Y => ∃ (U : Matrix (Fin t) (Fin l) ℚ) (Z : Matrix (Tag q) (Fin l) ℚ),
      MatLocal U ∧ BlockImage V ws Z ∧ Y = drawBlock V w * U + Z

lemma BlockImage.isLocal {V : Matrix (Tag q) (Fin t) ℚ} (hv : MatLocal V)
    {ws : List (Draw q (2^B))} {Y : Matrix (Tag q) (Fin l) ℚ} (h : BlockImage V ws Y) :
    MatLocal Y := by
  induction ws generalizing Y with
  | nil =>
    rw [BlockImage] at h; subst Y
    exact fun _ _ => Local.zero
  | cons w ws ih =>
    rw [BlockImage] at h
    obtain ⟨U,Z,hu,hz,rfl⟩ := h
    exact fun i j => (((local_drawBlock hv w).mul hu) i j).add (ih hz i j)

lemma BlockImage.scale {V : Matrix (Tag q) (Fin t) ℚ}
    {ws : List (Draw q (2^B))} {Y : Matrix (Tag q) (Fin l) ℚ} (h : BlockImage V ws Y) (d : ℕ) :
    BlockImage V ws ((2:ℚ)^d • Y) := by
  induction ws generalizing Y with
  | nil => rw [BlockImage] at h; rw [BlockImage,h,smul_zero]
  | cons w ws ih =>
    rw [BlockImage] at h
    obtain ⟨U,Z,hu,hz,rfl⟩ := h
    rw [BlockImage]
    exact ⟨_,_,hu.powScale d,ih hz, by rw [smul_add,Matrix.mul_smul]⟩

def Solves (M : Matrix (Fin s) (Tag q) ℚ) (V : Matrix (Tag q) (Fin t) ℚ)
    (ws : List (Draw q (2^B))) (b : ℕ) :=
  ∀ ⦃l : ℕ⦄ (W : Matrix (Fin s) (Fin l) ℚ), MatLocal W →
    ∃ Y, BlockImage V ws Y ∧ M*Y = (2:ℚ)^b • W

lemma Solves.mono {M : Matrix (Fin s) (Tag q) ℚ} {V : Matrix (Tag q) (Fin t) ℚ}
    {ws : List (Draw q (2^B))} {b c : ℕ} (h : Solves M V ws b) (hc : b ≤ c) :
    Solves M V ws c := by
  intro l W hw
  obtain ⟨Y,hy,he⟩ := h W hw
  refine ⟨_,hy.scale (c-b),?_⟩
  rw [Matrix.mul_smul,he,smul_smul,←pow_add,Nat.sub_add_cancel hc]

lemma Solves.step {M : Matrix (Fin s) (Tag q) ℚ} {V : Matrix (Tag q) (Fin t) ℚ}
    {ws : List (Draw q (2^B))} {w : Draw q (2^B)} {b c u : ℕ}
    {P : Matrix (Fin u) (Fin s) ℚ} (hm : MatLocal M) (hv : MatLocal V) (hp : MatLocal P)
    (h : Solves (P*M) V ws b)
    (hc : ∀ ⦃l : ℕ⦄ (W : Matrix (Fin s) (Fin l) ℚ), MatLocal W → P*W=0 →
       ∃ U : Matrix (Fin t) (Fin l) ℚ, MatLocal U ∧ M*drawBlock V w*U=(2:ℚ)^c • W) :
    Solves M V (w::ws) (c+b) := by
  intro l W hw
  obtain ⟨Y,hy,he⟩ := h _ (hp.mul hw)
  let E := (2:ℚ)^b • W - M*Y
  have hE : P*E=0 := by
    unfold E
    rw [Matrix.mul_sub,Matrix.mul_smul,←Matrix.mul_assoc,he,sub_self]
  obtain ⟨U,hu,hU⟩ := hc E ((hw.powScale b).minus (hm.mul (hy.isLocal hv))) hE
  refine ⟨drawBlock V w * U + (2:ℚ)^c • Y, ?_,?_⟩
  · rw [BlockImage]
    exact ⟨U,_,hu,hy.scale c,rfl⟩
  rw [Matrix.mul_add,←Matrix.mul_assoc,hU,Matrix.mul_smul,←smul_add]
  unfold E
  rw [sub_add_cancel,smul_smul,pow_add]

end TensorLimits.Interpolation

/-! # Lemma 12.3 with a quantitative depth and number of draws -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset Walsh Isolation
open scoped Classical
variable {s t k r a d l n q B : ℕ} {ι κ : Type}

/-- The hereditary row rank condition with constant 1/64. -/
def Hereditary (V : Matrix (Tag q) (Fin t) ℚ) (S : Set (Tag q)) :=
  ∀ {s : ℕ} (p : Fin s → Tag q), Function.Injective p → (∀ i, p i ∈ S) →
    s ≤ 64 * colDim (rowPicker p * V)

def Supported (M : Matrix (Fin s) (Tag q) ℚ) (S : Set (Tag q)) :=
  ∀ z, z ∉ S → ∀ i, M i z = 0

lemma Supported.left {M : Matrix (Fin s) (Tag q) ℚ} {S : Set (Tag q)}
    (h : Supported M S) (P : Matrix (Fin k) (Fin s) ℚ) : Supported (P*M) S := by
  intro z hz i
  simp [Matrix.mul_apply,h z hz]

def pivotDepth (K : ℕ) := 2*(K+1)
def stageCost (n q K s : ℕ) := 2*(q*(q*(2*s*(pivotDepth K+1))+1)+pivotDepth K+4*n*q+1)
def totalCost (n q K L s : ℕ) :=
  256*(4*q*q*(pivotDepth K+1))*s + L*(2*(q+pivotDepth K+4*n*q+1))

lemma cost_step {K L u : ℕ} (h : 256*u ≤ 255*s) :
    stageCost n q K s + totalCost n q K L u ≤ totalCost n q K (L+1) s := by
  unfold stageCost totalCost
  have hh := Nat.mul_le_mul_left (4*q*q*(pivotDepth K+1)) h
  nlinarith only [hh]

lemma cost_mono {K L u : ℕ} (h : u ≤ s) :
    totalCost n q K L u ≤ totalCost n q K L s :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

lemma decay_step {L u : ℕ} (h : 256*u ≤ 255*s) (ht : 255^(L+1)*s < 256^(L+1)) :
    255^L*u < 256^L := by
  rw [pow_succ,pow_succ] at ht
  by_contra! hh
  nlinarith only [Nat.mul_le_mul_left (255^L) h,Nat.mul_le_mul_left 256 hh,ht]

lemma decay_bound {K : ℕ} (hs : s ≤ 2^K) : 255^(256*(K+1))*s < 256^(256*(K+1)) := by
  have h : (255:ℕ)^256*2 < 256^256 := by decide +kernel
  have he := Nat.pow_lt_pow_left h (show K+1 ≠ 0 by omega)
  rw [mul_pow,←pow_mul,←pow_mul] at he
  exact (Nat.mul_le_mul_left _ (hs.trans (Nat.pow_le_pow_right (by decide) (by omega)))).trans_lt he

lemma projected_as_block {M : Matrix (Fin s) (Tag q) ℚ} {V : Matrix (Tag q) (Fin t) ℚ}
    (w : Draw q (2^B)) (f : Fin r → Fin s) (g : Fin r → Fin t) :
    projected univ (fun j z => M (f j) z) (fun z k => V z (g k)) (point w)
      = (M * drawBlock V w).submatrix f g := by
  ext i j
  simp only [projected,of_apply,submatrix_apply,Matrix.mul_apply,drawBlock]
  exact sum_congr rfl (fun z _ => by ring)

theorem simultaneous_step [Fintype ι] {K : ℕ}
    (hn : 2 ≤ n) (hq : q ≤ n) (hs : Fintype.card ι ≤ 2^(n+1)) (hnK : n ≤ 2^K)
    (s t : ι → ℕ) (hsn : ∀ i, s i ≤ n)
    (S : ι → Set (Tag q)) (M : ∀ i, Matrix (Fin (s i)) (Tag q) ℚ)
    (hM : ∀ i, MatLocal (M i)) (hS : ∀ i, Supported (M i) (S i))
    (V : ∀ i, Matrix (Tag q) (Fin (t i)) ℚ)
    (hV : ∀ i, Binary (V i)) (hR : ∀ i, Hereditary (V i) (S i))
    (C : ∀ i, Matrix (Tag q) (Fin (s i)) ℚ) (hc : ∀ i, MatLocal (C i))
    (he : ∀ i, M i*C i = 1) :
    ∃ w : Draw q (2^(4*n)), ∀ i,
    ∃ u : ℕ, u ≤ s i ∧ 256*u ≤ 255*s i ∧
      ∃ (P : Matrix (Fin u) (Fin (s i)) ℚ) (Z : Matrix (Fin (s i)) (Fin u) ℚ),
       MatLocal P ∧ MatLocal Z ∧ P*Z=1 ∧
       ∀ ⦃l : ℕ⦄ (W : Matrix (Fin (s i)) (Fin l) ℚ), MatLocal W → P*W=0 →
       ∃ U : Matrix (Fin (t i)) (Fin l) ℚ, MatLocal U ∧ M i*drawBlock (V i) w*U=(2:ℚ)^(stageCost n q K (s i)) • W := by
  let r := fun i => (s i+127)/128
  let R := fun i => q*(2*s i*(pivotDepth K+1))+1
  have hr (i : ι) : r i ≤ s i := by unfold r; omega
  have hblock (i : ι) (p : Fin (s i) → Tag q) (hp : Function.Injective p)
      (hd : ((M i).submatrix id p).det ≠ 0) :
      ∃ (L : Matrix (Fin (r i)) (Fin (s i)) ℚ) (U : Matrix (Fin (t i)) (Fin (r i)) ℚ),
        MatLocal L ∧ MatLocal U ∧ L * (rowPicker p * V i) * U =
          (2:ℚ)^pivotDepth K • (1 : Matrix (Fin (r i)) (Fin (r i)) ℚ) := by
    have hs' : ∀ j, p j ∈ S i := by
      intro j
      by_contra hh
      exact hd (det_eq_zero_of_column_eq_zero j (fun a => hS i _ hh a))
    have hr' := hR i p hp hs'
    refine binary_block _ ?_ ?_ ((hsn i).trans hnK)
    · rw [pick_mul]; exact fun _ _ => hV i _ _
    · unfold r; omega
  obtain ⟨w,hw⟩ := simultaneous_projected hn hq hs s t r (fun _ => pivotDepth K) R
    (fun i => (hr i).trans (hsn i)) M V (fun i => (hV i).isLocal) C hc he hblock
    (fun i => Nat.lt_succ_self _)
  refine ⟨w,fun i => ?_⟩
  obtain ⟨f,g,hfg⟩ := hw i
  rw [projected_as_block (M:=M i) (V:=V i),
    show (q*R i+pivotDepth K)*r i+1+4*n*r i*q = (q*R i+pivotDepth K+4*n*q)*r i+1 by ring] at hfg
  obtain ⟨u,hu,hu',P,Z,hp,hz,he',hh⟩ :=
    extract_projection ((hM i).mul (local_drawBlock (hV i).isLocal w)) (hr i) f g hfg
  exact ⟨u,hu,by unfold r at hu'; omega,P,Z,hp,hz,he',hh⟩


theorem interpolation_iteration [Fintype ι] {K : ℕ}
    (hn : 2 ≤ n) (hq : q ≤ n) (hs : Fintype.card ι ≤ 2^(n+1)) (hnK : n ≤ 2^K)
    (t : ι → ℕ) (S : ι → Set (Tag q)) (V : ∀ i, Matrix (Tag q) (Fin (t i)) ℚ)
    (hV : ∀ i, Binary (V i)) (hR : ∀ i, Hereditary (V i) (S i))
    (L : ℕ) (s : ι → ℕ) (hsn : ∀ i, s i ≤ n)
    (M : ∀ i, Matrix (Fin (s i)) (Tag q) ℚ)
    (hM : ∀ i, MatLocal (M i)) (hS : ∀ i, Supported (M i) (S i))
    (C : ∀ i, Matrix (Tag q) (Fin (s i)) ℚ) (hc : ∀ i, MatLocal (C i))
    (he : ∀ i, M i*C i = 1)
    (hL : ∀ i, 255^L*s i < 256^L) :
    ∃ ws : List (Draw q (2^(4*n))), ws.length=L ∧
      ∀ i, Solves (M i) (V i) ws (totalCost n q K L (s i)) := by
  induction L generalizing s with
  | zero =>
    refine ⟨[],rfl,?_⟩
    intro i l W _
    refine ⟨0,by rw [BlockImage],?_⟩
    ext x y
    have h := hL i
    simp only [pow_zero,one_mul] at h
    have := x.isLt
    omega
  | succ L ih =>
    obtain ⟨w,hw⟩ := simultaneous_step hn hq hs hnK s t hsn S M hM hS V hV hR C hc he
    choose u hu hdec P Z hp hz he' hker using hw
    obtain ⟨ws,hlen,hsol⟩ := ih u (fun i => (hu i).trans (hsn i))
      (fun i => P i*M i) (fun i => (hp i).mul (hM i)) (fun i => (hS i).left (P i))
      (fun i => C i*Z i) (fun i => (hc i).mul (hz i))
      (fun i => by rw [Matrix.mul_assoc,←Matrix.mul_assoc (M i),he,Matrix.one_mul,he'])
      (fun i => decay_step (hdec i) (hL i))
    refine ⟨w::ws,by simp [hlen],fun i => ?_⟩
    exact (Solves.step (hM i) (hV i).isLocal (hp i) (hsol i) (hker i)).mono (cost_step (hdec i))

/-- Quantitative simultaneous interpolation. For K a binary logarithm of n,
q ≤ K, the displayed depth is O(n(K+1)^3). The listed rows are arbitrary
distinct tags, and the rank assumption only concerns their subsets. -/
theorem simultaneous_interpolation [Fintype ι] {K : ℕ}
    (hn : 2 ≤ n) (hq : q ≤ n) (hs : Fintype.card ι ≤ 2^(n+1)) (hnK : n ≤ 2^K)
    (s t : ι → ℕ) (hsn : ∀ i, s i ≤ n)
    (p : ∀ i, Fin (s i) → Tag q) (hp : ∀ i, Function.Injective (p i))
    (V : ∀ i, Matrix (Tag q) (Fin (t i)) ℚ)
    (hV : ∀ i, Binary (V i)) (hR : ∀ i, Hereditary (V i) (Set.range (p i))) :
    ∃ ws : List (Draw q (2^(4*n))), ws.length=256*(K+1) ∧
      ∀ i, Solves (rowPicker (p i)) (V i) ws (totalCost n q K (256*(K+1)) n) := by
  have hS (i : ι) : Supported (rowPicker (p i)) (Set.range (p i)) := by
    intro z hz j
    simp [rowPicker,show p i j ≠ z from fun h => hz ⟨j,h⟩]
  obtain ⟨ws,hlen,hsol⟩ := interpolation_iteration hn hq hs hnK t
    (fun i => Set.range (p i)) V hV hR (256*(K+1)) s hsn
    (fun i => rowPicker (p i)) (fun i => picker_local (p i)) hS
    (fun i => (rowPicker (p i))ᵀ) (fun i => (picker_local (p i)).transp)
    (fun i => pick_id (hp i)) (fun i => decay_bound ((hsn i).trans hnK))
  exact ⟨ws,hlen,fun i => Solves.mono (hsol i) (cost_mono (hsn i))⟩

end TensorLimits.Interpolation

/-! # From the Walsh rank lemma to the simultaneous interpolation hypothesis -/
noncomputable section
namespace TensorLimits.Interpolation
open Depth Matrix Finset Walsh Isolation Module
open scoped Classical
variable {q a : ℕ}

def walshMatrix (a : ℕ) (u : Fin q → ℤ) (t : ℤ) : Matrix (Tag q) (Fin (a+1)) ℚ :=
  Matrix.of fun z j => if j.val < a then digit (t - dot z u) j.val else 1

lemma walsh_binary (a : ℕ) (u : Fin q → ℤ) (t : ℤ) : Binary (walshMatrix a u t) := by
  intro z j
  simp only [walshMatrix,of_apply]
  split
  · unfold digit
    have hh (x : ℤ) : x%2=0 ∨ x%2=1 := by omega
    rcases hh ((t - dot z u) / 2^j.val) with h|h <;> simp [h]
  · exact Or.inr rfl

lemma walsh_hereditary (u : Fin q → ℤ) (t : ℤ)
    (h : ∀ S : Finset (Tag q), S.card ≤ 64 * finrank ℚ (digitSpace S a u t))
    (T : Set (Tag q)) : Hereditary (walshMatrix a u t) T := by
  intro s p hp _
  let S := univ.image p
  have hs : S.card=s := by simp [S,card_image_of_injective _ hp]
  have hx : ∀ z : S, ∃ i, p i = z.val := fun z => by
    simpa only [S,Finset.mem_image,Finset.mem_univ,true_and] using z.property
  choose g hg using hx
  let L : (Fin s → ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun v z => v (g z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M := rowPicker p * walshMatrix a u t
  let W := Submodule.span ℚ (Set.range M.col)
  have hsub : digitSpace S a u t ≤ W.map L := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases hv with hv | ⟨j,hj,hv⟩
    · refine ⟨M.col (Fin.last a),Submodule.subset_span ⟨_,rfl⟩,?_⟩
      rw [hv]
      ext z
      change M (g z) (Fin.last a) = 1
      simp [M,pick_mul,walshMatrix]
    · refine ⟨M.col ⟨j,by omega⟩,Submodule.subset_span ⟨_,rfl⟩,?_⟩
      rw [hv]
      ext z
      change M (g z) ⟨j,by omega⟩ = _
      simp [M,pick_mul,walshMatrix,hg,hj]
  exact (hs.symm.le.trans (h S)).trans (Nat.mul_le_mul_left _ ((Submodule.finrank_mono hsub).trans
    (Submodule.finrank_map_le L W)))


lemma totalCost_bound {n K : ℕ} (hn : 2 ≤ n) (hq : q ≤ K) :
    totalCost n q K (256*(K+1)) n ≤ 7168*n*(K+1)^3 := by
  unfold totalCost pivotDepth
  have hq' : q ≤ K+1 := by omega
  have hq'' := Nat.mul_le_mul_left n hq'
  have hkn : K+1 ≤ n*(K+1) := Nat.le_mul_of_pos_left _ (by omega)
  have h0 : 2*(K+1)+1 ≤ 3*(K+1) := by omega
  have h1 : q+2*(K+1)+4*n*q+1 ≤ 8*n*(K+1) := by nlinarith only [hq',hq'',hkn]
  calc
    _ ≤ 256*(4*(K+1)*(K+1)*(3*(K+1)))*n + 256*(K+1)*(2*(8*n*(K+1))) := by gcongr
    _ = 3072*n*(K+1)^3 + 4096*n*(K+1)^2 := by ring
    _ ≤ 3072*n*(K+1)^3 + 4096*n*(K+1)^3 := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))) _
    _ = _ := by ring
end TensorLimits.Interpolation

namespace TensorLimits.Interpolation
open Walsh Isolation Matrix

/-- A single family of weights and interpolation draws works for every
offset and even for the full tag set before restricting to eligible rows. -/
theorem walsh_simultaneous (n : ℕ) (hn : 200 ≤ n) :
    ∃ q a : ℕ, 0 < q ∧ a+q = n ∧ 100*2^q ≤ n ∧ n < 200*2^q ∧
    ∃ u : Fin q → ℤ, (∀ i, 0 < u i) ∧ (∑ i, u i) ≤ 2^a ∧
    ∃ (p : Fin (2^q) ≃ Tag q) (ws : List (Draw q (2^(4*n)))),
      ws.length = 256*(q+9) ∧ ∀ i : Fin (2^(a+1)),
      Solves (rowPicker p) (walshMatrix a u i.val) ws (7168*n*(q+9)^3) := by
  obtain ⟨q,a,hq,ha,hm,hm',u,hu,hs,h⟩ := hereditary_rank n hn
  let p := (Fintype.equivFinOfCardEq (α:=Tag q) (n:=2^q) (by simp [Tag])).symm
  have hc : Fintype.card (Fin (2^(a+1))) ≤ 2^(n+1) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hnK : n ≤ 2^(q+8) := by rw [pow_add]; omega
  have hr (i : Fin (2^(a+1))) : Hereditary (walshMatrix a u i.val) (Set.range p) := by
    apply walsh_hereditary
    exact h i.val (by omega) (by exact_mod_cast i.isLt)
  obtain ⟨ws,hws,hsol⟩ := simultaneous_interpolation (by omega : 2 ≤ n) (by omega : q ≤ n)
    hc hnK (fun _ => 2^q) (fun _ => a+1) (fun _ => by change 2^q ≤ n; omega)
    (fun _ => p) (fun _ => p.injective)
    (fun i => walshMatrix a u i.val) (fun _ => walsh_binary _ _ _) hr
  exact ⟨q,a,hq,ha,hm,hm',u,hu,hs,p,ws,hws,fun i =>
    Solves.mono (hsol i) (totalCost_bound (by omega) (by omega))⟩

end TensorLimits.Interpolation
