import Geometry.Histories
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Joint rank and deletion bound, Lemma 5.3

A tensor in E^⊗t ⊗ W is represented by its W-valued multilinear
contraction on t copies of the dual of E. This allows W of arbitrary
dimension. Only the given subspace V needs to be finite dimensional.
Uniform probabilities are written as inequalities of finite counts.
-/

noncomputable section
namespace TensorLimits.Projection
open Module Finset TensorLimits.Histories
open scoped Classical

variable {F E W : Type*} [Field F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E] [AddCommGroup W] [Module F W]
  {p t : ℕ}

abbrev Tensor (F E W : Type*) [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup W] [Module F W] (t : ℕ) :=
  MultilinearMap F (fun _ : Fin t => Dual F E) W

/-- A basis of the dual determines a primal basis via the double dual. -/
def primal (b : Basis (Fin p) F (Dual F E)) : Basis (Fin p) F E :=
  b.dualBasis.map (evalEquiv F E).symm

theorem primal_dual (b : Basis (Fin p) F E) : primal b.dualBasis = b := by
  apply DFunLike.ext
  intro i
  apply b.ext_elem
  intro j
  rw [←Basis.dualBasis_apply, ←Basis.dualBasis_apply b j (b i)]
  simp only [primal, Basis.map_apply, apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]
  simp [eq_comm]

theorem dual_primal (b : Basis (Fin p) F (Dual F E)) :
    (primal b).dualBasis = b := by
  apply DFunLike.ext
  intro i
  apply (primal b).ext
  intro j
  rw [Basis.dualBasis_apply_self]
  simp only [primal, Basis.map_apply, apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]
  simp [eq_comm]

/-- The sample space is all ordered dual bases, with no multiplicity.
Changing the fixed primal frame by g and taking its dual is a bijection. -/
def frames (b : Basis (Fin p) F E) :
    (E ≃ₗ[F] E) ≃ Basis (Fin p) F (Dual F E) where
  toFun g := (b.map g).dualBasis
  invFun c := b.equiv (primal c) (Equiv.refl _)
  left_inv g := by
    dsimp only
    rw [primal_dual]
    apply b.ext'
    intro i
    simp
  right_inv c := by
    have h : b.map (b.equiv (primal c) (Equiv.refl _)) = primal c := by
      apply DFunLike.ext
      intro i
      simp
    dsimp only
    rw [h, dual_primal]

omit [FiniteDimensional F E] in
theorem pairing (b : Basis (Fin p) F E) (g : E ≃ₗ[F] E) (i j : Fin p) :
    (b.map g).dualBasis i (g (b j)) = if j = i then 1 else 0 := by
  rw [←Basis.map_apply, Basis.dualBasis_apply_self]

abbrev Test (F E W : Type*) [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup W] [Module F W] (t : ℕ) :=
  (Fin t → Dual F E) × Dual F W

/-- Fix t-1 arguments and a coefficient functional on W. Evaluation in
the remaining slot is in the double dual and gives a vector of E. -/
def slice (j : Fin t) (a : Test F E W t) : Tensor F E W t →ₗ[F] E where
  toFun m := (evalEquiv F E).symm (a.2.comp (m.toLinearMap a.1 j))
  map_add' m n := by
    rw [←map_add]
    apply congrArg
    apply LinearMap.ext
    intro x
    simp
  map_smul' c m := by
    simp only [RingHom.id_apply]
    rw [←map_smul]
    apply congrArg
    apply LinearMap.ext
    intro x
    simp

theorem slice_eval (j : Fin t) (a : Test F E W t) (m : Tensor F E W t) (x : Dual F E) :
    x (slice j a m) = a.2 (m (Function.update a.1 j x)) := by
  change x ((evalEquiv F E).symm _) = _
  rw [apply_evalEquiv_symm_apply]
  rfl

theorem slice_separates (j : Fin t) (m : Tensor F E W t)
    (h : ∀ a, slice j a m = 0) : m = 0 := by
  apply MultilinearMap.ext
  intro x
  apply (forall_dual_apply_eq_zero_iff F (m x)).mp
  intro φ
  have he := slice_eval j (x,φ) m (x j)
  rw [h, map_zero] at he
  simpa using he.symm


abbrev Frames (F E : Type*) [Field F] [AddCommGroup E] [Module F E] (p t : ℕ) :=
  Fin t → Basis (Fin p) F (Dual F E)

def atIndex (B : Frames F E p t) (c : Fin t → Fin p) : Tensor F E W t →ₗ[F] W where
  toFun m := m (fun j => B j (c j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Delete the entry indexed by the constant top tuple. -/
def deleteTop (B : Frames F E p t) (top : Fin p) :
    Tensor F E W t →ₗ[F] ({c : Fin t → Fin p // c ≠ fun _ => top} → W) :=
  LinearMap.pi (fun c => atIndex B c.val)

def allZero (B : Frames F E p t) (zero : Fin p) :
    Tensor F E W t →ₗ[F] W := atIndex B (fun _ => zero)

def change (b : Basis (Fin p) F E) (g : Fin t → E ≃ₗ[F] E) : Frames F E p t :=
  fun j => frames b (g j)

theorem change_pairing (b : Basis (Fin p) F E) (g : Fin t → E ≃ₗ[F] E)
    (j : Fin t) (i k : Fin p) :
    change b g j i (g j (b k)) = if k = i then 1 else 0 := pairing b (g j) i k

def pureTensor (v : Fin t → E) (z : W) : Tensor F E W t :=
  (MultilinearMap.mkPiRing F (Fin t) z).compLinearMap (fun j => Dual.eval F E (v j))

omit [FiniteDimensional F E] in
theorem pure_apply (v : Fin t → E) (z : W) (a : Fin t → Dual F E) :
    pureTensor (F:=F) v z a = (∏ j, a j (v j)) • z := rfl

/-- If all coordinates except all-top vanish, the multilinear tensor
is exactly the product of the t top vectors with its all-top value. -/
theorem supported_top (b : Basis (Fin p) F E) (g : Fin t → E ≃ₗ[F] E)
    (top : Fin p) (m : Tensor F E W t) (hm : deleteTop (change b g) top m = 0) :
    m = pureTensor (fun j => g j (b top)) (atIndex (change b g) (fun _ => top) m) := by
  apply Basis.ext_multilinear (change b g)
  intro c
  rw [pure_apply]
  simp only [change_pairing]
  by_cases h : c = fun _ => top
  · subst c
    simp only [if_true, Finset.prod_const_one, one_smul]
    rfl
  · obtain ⟨j,hj⟩ : ∃ j, c j ≠ top := by
      by_contra! hh
      exact h (funext hh)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg (Ne.symm hj)), zero_smul]
    exact congrFun hm ⟨c,h⟩

theorem allZero_kernel (b : Basis (Fin p) F E) (g : Fin t → E ≃ₗ[F] E)
    {top zero : Fin p} (hne : top ≠ zero) (j : Fin t) (m : Tensor F E W t)
    (hm : m ∈ axis (slice j) (g j (b top))) :
    allZero (change b g) zero m = 0 := by
  apply (forall_dual_apply_eq_zero_iff F _).mp
  intro φ
  let x := fun k => change b g k zero
  have hx : slice j (x,φ) m ∈ F ∙ g j (b top) :=
    (Submodule.mem_iInf _).mp hm (x,φ)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
  have he := slice_eval j (x,φ) m (x j)
  rw [←hc, map_smul, show x j (g j (b top)) = 0 by rw [show x j = change b g j zero from rfl,
    change_pairing, if_neg hne], smul_zero] at he
  change φ (m x) = 0
  simpa using he.symm

theorem deletion_kernel (b : Basis (Fin p) F E) (g : Fin t → E ≃ₗ[F] E)
    (top : Fin p) (m : Tensor F E W t) (hm : deleteTop (change b g) top m = 0)
    (j : Fin t) : m ∈ axis (slice j) (g j (b top)) := by
  rw [axis, Submodule.mem_iInf]
  intro a
  rw [Submodule.mem_comap, Submodule.mem_span_singleton]
  let u := slice j a m
  let B := (b.map (g j))
  refine ⟨B.dualBasis top u, ?_⟩
  apply B.ext_elem
  intro i
  rw [←Basis.dualBasis_apply, ←Basis.dualBasis_apply, map_smul]
  change B.dualBasis top u • change b g j i (g j (b top)) = change b g j i (slice j a m)
  rw [change_pairing]
  by_cases hi : top = i
  · subst i
    rw [if_pos rfl,smul_eq_mul,mul_one]
    rfl
  · rw [if_neg hi, smul_zero, slice_eval, supported_top b g top m hm, pure_apply]
    have h0 : Function.update a.1 j (change b g j i) j (g j (b top)) = 0 := by
      rw [Function.update_self, change_pairing, if_neg hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_smul, map_zero]


/-- Event of the two conditions for a chosen tuple of dual bases. -/
def bad (V : Submodule F (Tensor F E W t)) (r Δ : ℕ)
    (zero top : Fin p) (B : Frames F E p t) : Prop :=
  r - Δ ≤ finrank F (LinearMap.range ((allZero B zero).domRestrict V)) ∧
    ¬Function.Injective ((deleteTop B top).domRestrict V)

variable {n h r Δ : ℕ}

def tests (V : Submodule F (Tensor F E W (n+1))) (k : ℕ) (a : Test F E W (n+1)) :
    V →ₗ[F] E :=
  (slice (if hk : k < n+1 then ⟨k,hk⟩ else 0) a).domRestrict V

theorem tests_separate (V : Submodule F (Tensor F E W (n+1))) (k : ℕ) (x : V)
    (hx : ∀ a, tests V k a x = 0) : x = 0 := by
  exact Subtype.ext (slice_separates (if hk : k < n+1 then ⟨k,hk⟩ else 0) x.val hx)

theorem axes_iff (V : Submodule F (Tensor F E W (n+1))) (j : Fin (n+1)) (v : E) (x : V) :
    x ∈ axis (tests V j.val) v ↔ x.val ∈ axis (slice j) v := by
  simp only [axis, Submodule.mem_iInf, Submodule.mem_comap, tests, dif_pos j.isLt]
  rfl

/-- Count after changing the fixed reference frame independently by
invertible maps. The state space is V itself, even when W is infinite. -/
theorem gl_count [Fintype F] [Fintype E] [Fintype (E ≃ₗ[F] E)]
    (b : Basis (Fin p) F E) (hp : 2 ≤ p) (he : n+1 = 2*(h+1)) (hΔ : Δ ≤ p^h)
    {top zero : Fin p} (hne : top ≠ zero)
    (V : Submodule F (Tensor F E W (n+1))) [FiniteDimensional F V] (hV : finrank F V ≤ r) :
    (univ.filter (fun g => bad V r Δ zero top (change b g))).card * Fintype.card F ^ (h+1) ≤
      2^n * Fintype.card (E ≃ₗ[F] E) ^ (n+1) := by
  have hd : finrank F E = p := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  let s₀ : State F V := (0,⊤)
  apply joint_count hp he hΔ (rank_nonincreasing (tests V) (b top))
    (rare_step (by omega) hd (tests V) (tests_separate V) (b top) (b.ne_zero top))
    (next (tests V) (b top) s₀)
  · intro g hg
    let proj := (allZero (change b g) zero).domRestrict V
    have hle : axis (tests V 0) (g 0 (b top)) ≤ LinearMap.ker proj := by
      intro y hy
      exact LinearMap.mem_ker.mpr (allZero_kernel b g hne 0 y.val
        ((axes_iff V 0 _ y).mp hy))
    have hr := proj.finrank_range_add_finrank_ker
    have hdim := Submodule.finrank_mono hle
    have hs : r-Δ ≤ finrank F (LinearMap.range proj) := hg.1
    change finrank F (⊤ ⊓ axis (tests V 0) (g 0 (b top)) : Submodule F V) ≤ Δ
    rw [top_inf_eq]
    omega
  · intro g hg
    let del := (deleteTop (change b g) top).domRestrict V
    have hne' : LinearMap.ker del ≠ ⊥ := fun h => hg.2 (LinearMap.ker_eq_bot.mp h)
    obtain ⟨y,hy,hny⟩ := (Submodule.ne_bot_iff _).mp hne'
    have hy' := deletion_kernel b g top y.val (LinearMap.mem_ker.mp hy)
    have hend : y ∈ (finish (next (tests V) (b top)) (n+1) s₀ g).2 := by
      refine finish_mem _ _ _ _ _ _ (Submodule.mem_top) ?_
      intro j
      change y ∈ axis (tests V (0+j.val)) (g j (b top))
      rw [zero_add, axes_iff]
      exact hy' j
    have hpos : (finish (next (tests V) (b top)) (n+1) s₀ g).2 ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨y,hend,hny⟩
    have lt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hpos)
    rw [finrank_bot] at lt
    exact lt

omit [FiniteDimensional F E] in
def glFinite [Fintype E] : Fintype (E ≃ₗ[F] E) :=
  Fintype.ofInjective (fun g : E ≃ₗ[F] E => (g : E → E))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

theorem ordered_count [Fintype F] (b : Basis (Fin p) F E)
    (hp : 2 ≤ p) (he : n+1 = 2*(h+1)) (hΔ : Δ ≤ p^h)
    {top zero : Fin p} (hne : top ≠ zero)
    (V : Submodule F (Tensor F E W (n+1))) [FiniteDimensional F V] (hV : finrank F V ≤ r) :
    Nat.card {B : Frames F E p (n+1) // bad V r Δ zero top B} * Fintype.card F ^ (h+1) ≤
      2^n * Nat.card (Frames F E p (n+1)) := by
  letI : Fintype E := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  letI : Fintype (E ≃ₗ[F] E) := glFinite
  letI : Fintype (Basis (Fin p) F (Dual F E)) := Fintype.ofEquiv _ (frames b)
  let e : (Fin (n+1) → E ≃ₗ[F] E) ≃ Frames F E p (n+1) :=
    Equiv.piCongrRight (fun _ => frames b)
  have hc : (univ.filter (fun g => bad V r Δ zero top (change b g))).card =
      (univ.filter (bad V r Δ zero top)).card := Finset.card_equiv e (fun g => by
        simp only [mem_filter,mem_univ,true_and]; rfl)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ←hc,
    Nat.card_eq_fintype_card, ←Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  exact gl_count b hp he hΔ hne V hV


/-- Lemma 5.3 for an arbitrary p-dimensional factor. The exponent t-1
on the right is stronger than t. The upper bound on Δ is sufficient
even for Δ = 0. -/
theorem joint_bound [Fintype F] (b : Basis (Fin p) F E) (hp : 2 ≤ p)
    (ht : 2 ≤ t) (he : Even t) (hΔ : Δ ≤ p^(t/2-1))
    {top zero : Fin p} (hne : top ≠ zero)
    (V : Submodule F (Tensor F E W t)) [FiniteDimensional F V] (hV : finrank F V ≤ r) :
    Nat.card {B : Frames F E p t // bad V r Δ zero top B} * Fintype.card F ^ (t/2) ≤
      2^(t-1) * Nat.card (Frames F E p t) := by
  cases t with
  | zero => omega
  | succ n =>
    have ht' : n+1 = 2*((n+1)/2-1+1) := by
      obtain ⟨m,hm⟩ := he
      omega
    have h := ordered_count b hp ht' hΔ hne V hV
    rw [show (n+1)/2-1+1 = (n+1)/2 by omega] at h
    exact h

/-- Lemma 5.3 in the paper's coordinates. Uniform independent ordered
dual bases are counted by the full product sample space. The two rank
conditions are evaluated on the very same tuple of bases. -/
theorem lemma_5_3 [Fintype F] (hp : 2 ≤ p) (ht : 2 ≤ t) (he : Even t)
    (hΔ : Δ ≤ p^(t/2-1))
    (V : Submodule F (Tensor F (Fin p → F) W t)) [FiniteDimensional F V]
    (hV : finrank F V ≤ r) :
    Nat.card {B : Frames F (Fin p → F) p t //
      bad V r Δ ⟨0,by omega⟩ ⟨p-1,by omega⟩ B} * Fintype.card F ^ (t/2) ≤
      2^t * Nat.card (Frames F (Fin p → F) p t) := by
  have hne : (⟨p-1,by omega⟩ : Fin p) ≠ ⟨0,by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  exact (joint_bound (Pi.basisFun F (Fin p)) hp ht he hΔ hne V hV).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))



/-! ## Coordinates and basis changes -/

abbrev ArraySpace (p t : ℕ) (W : Type*) := (Fin t → Fin p) → W

def read (B : Frames F E p t) : Tensor F E W t →ₗ[F] ArraySpace p t W :=
  LinearMap.pi (fun c => atIndex B c)

omit [FiniteDimensional F E] in
theorem read_injective (B : Frames F E p t) :
    Function.Injective (read (W:=W) B) :=
  fun _ _ h => Basis.ext_multilinear B (fun c => congrFun h c)

theorem primal_pair (B : Basis (Fin p) F (Dual F E)) (i j : Fin p) :
    B i (primal B j) = if j = i then 1 else 0 := by
  simpa only [dual_primal] using (Basis.dualBasis_apply_self (primal B) i j)

theorem read_pure (B : Frames F E p t) (c d : Fin t → Fin p) (z : W) :
    atIndex B d (pureTensor (fun j => primal (B j) (c j)) z) =
      if c = d then z else 0 := by
  change pureTensor (F:=F) _ _ (fun j => B j (d j)) = _
  rw [pure_apply]
  simp only [primal_pair]
  by_cases h : c = d
  · subst c
    simp
  · obtain ⟨j,hj⟩ : ∃ j, c j ≠ d j := by
      by_contra! hh
      exact h (funext hh)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_smul, if_neg h]

def reconstruct (B : Frames F E p t) (x : ArraySpace p t W) : Tensor F E W t :=
  ∑ c, pureTensor (fun j => primal (B j) (c j)) (x c)

theorem read_reconstruct (B : Frames F E p t) (x : ArraySpace p t W) :
    read B (reconstruct B x) = x := by
  funext d
  change atIndex B d (reconstruct B x) = x d
  simp [reconstruct, map_sum, read_pure]

/-- Canonical finite-coordinate tensor model. Every array of W-valued
entries occurs, and every contraction is determined by this array. -/
def coordinates (B : Frames F E p t) :
    Tensor F E W t ≃ₗ[F] ArraySpace p t W :=
  LinearEquiv.ofBijective (read B)
    ⟨read_injective B, fun x => ⟨_,read_reconstruct B x⟩⟩

/-- Coordinate slices that cannot be reconstructed after losing the
all-top value are precisely nonzero elements of the restricted kernel. -/
def missing (A : Submodule F (ArraySpace p t W)) (r Δ : ℕ) (zero top : Fin p) : Prop :=
  r - Δ ≤ finrank F (A.map (LinearMap.proj (fun _ => zero))) ∧
  ∃ x ∈ A, x ≠ 0 ∧ ∀ c, c ≠ (fun _ => top) → x c = 0

omit [FiniteDimensional F E] in
theorem bad_iff_missing (V : Submodule F (Tensor F E W t))
    (zero top : Fin p) (B : Frames F E p t) :
    bad V r Δ zero top B ↔ missing (V.map (read B)) r Δ zero top := by
  unfold bad missing
  have hr : (V.map (read B)).map (LinearMap.proj (fun _ => zero)) =
      LinearMap.range ((allZero B zero).domRestrict V) := by
    rw [←Submodule.map_comp]
    ext z
    rw [Submodule.mem_map,LinearMap.mem_range]
    exact ⟨fun ⟨y,hy,e⟩ => ⟨⟨y,hy⟩,e⟩, fun ⟨y,e⟩ => ⟨y.val,y.property,e⟩⟩
  rw [hr, ←LinearMap.ker_eq_bot, ←ne_eq, Submodule.ne_bot_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨y,hy,hn⟩
    refine ⟨read B y.val, ⟨_,y.property,rfl⟩, ?_, ?_⟩
    · intro h
      exact hn (Subtype.ext (read_injective B (h.trans (map_zero _).symm)))
    · intro c hc
      exact congrFun (LinearMap.mem_ker.mp hy) ⟨c,hc⟩
  · rintro ⟨x,⟨y,hy,rfl⟩,hx,he⟩
    refine ⟨⟨y,hy⟩, LinearMap.mem_ker.mpr ?_, ?_⟩
    · funext c
      exact he c.val c.property
    · intro h
      have hz : y = 0 := congrArg (fun z : V => z.val) h
      exact hx (hz ▸ map_zero _)


/-! ## Mixing for the random contractions in Theorem 5.1 -/

theorem average_count {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] {P Q : ℕ}
    (event : A → Prop) (mix : B → A ≃ A)
    (h : ∀ a, (univ.filter (fun b => event (mix b a))).card * Q ≤ P * Fintype.card B) :
    (univ.filter event).card * Q ≤ P * Fintype.card A := by
  have hc (b : B) : (univ.filter (fun a => event (mix b a))).card =
      (univ.filter event).card :=
    Finset.card_equiv (mix b) (by intro; simp)
  have hs : (∑ a, (univ.filter (fun b => event (mix b a))).card) =
      Fintype.card B * (univ.filter event).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [←Finset.card_filter, hc]
    simp
  have hh := Finset.sum_le_sum (s:=univ) (fun a _ => h a)
  rw [←Finset.sum_mul, hs, Finset.sum_const, smul_eq_mul, card_univ,
    mul_assoc, ←mul_assoc (Fintype.card A), mul_comm (Fintype.card A) P,
    mul_comm (P * Fintype.card A)] at hh
  exact Nat.le_of_mul_le_mul_left hh Fintype.card_pos

variable {M : Type*} [AddCommGroup M] [Module F M]

abbrev Row (F M W : Type*) [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup W] [Module F W] (t : ℕ) :=
  MultilinearMap F (fun _ : Fin t => M) W

/-- The list of selected contraction vectors at each block. Sampling
uniformly from this type makes all chosen vectors independent. -/
abbrev Vectors (M : Type*) (p t : ℕ) := Fin t → Fin p → M

def pack (B : Frames F E p t) : Vectors M p t ≃ (Fin t → Dual F E →ₗ[F] M) :=
  Equiv.piCongrRight (fun j => ((B j).constr F).toEquiv)

def pull (a : Fin t → Dual F E →ₗ[F] M) : Row F M W t →ₗ[F] Tensor F E W t :=
  MultilinearMap.compLinearMapₗ a

def entries (x : Vectors M p t) : Row F M W t →ₗ[F] ArraySpace p t W where
  toFun m c := m (fun j => x j (c j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional F E] in
theorem read_pack (B : Frames F E p t) (x : Vectors M p t) :
    (read (W:=W) B).comp (pull (pack B x)) = entries x := by
  apply LinearMap.ext
  intro m
  funext c
  change m (fun j => (B j).constr F (x j) (B j (c j))) = m (fun j => x j (c j))
  simp

/-- Re-express each selected list in the new frame. This is a permutation
of the full sample space, including all linearly dependent lists. -/
def mix (D B : Frames F E p t) : Vectors M p t ≃ Vectors M p t :=
  (pack D).trans (pack B).symm

omit [FiniteDimensional F E] in
theorem mixed_table (D B : Frames F E p t) (x : Vectors M p t)
    (V : Submodule F (Row F M W t)) :
    V.map (entries (mix D B x)) = (V.map (pull (pack D x))).map (read B) := by
  rw [←Submodule.map_comp, ←read_pack B]
  simp [mix]


/-- The mixed tensor is fixed before choosing an auxiliary frame.
Averaging over the frame is legitimate because every mixing permutation
preserves the original uniform distribution of the vectors. -/
theorem sampling_bound [Fintype F] [Fintype M]
    (hp : 2 ≤ p) (ht : 2 ≤ t) (he : Even t) (hΔ : Δ ≤ p^(t/2-1))
    {top zero : Fin p} (hne : top ≠ zero)
    (V : Submodule F (Row F M W t)) [FiniteDimensional F V] (hV : finrank F V ≤ r) :
    (univ.filter (fun x : Vectors M p t => missing (V.map (entries x)) r Δ zero top)).card *
      Fintype.card F ^ (t/2) ≤ 2^(t-1) * Fintype.card (Vectors M p t) := by
  let b := Pi.basisFun F (Fin p)
  let D : Frames F (Fin p → F) p t := fun _ => b.dualBasis
  letI : Fintype ((Fin p → F) ≃ₗ[F] (Fin p → F)) := glFinite
  letI : Fintype (Basis (Fin p) F (Dual F (Fin p → F))) := Fintype.ofEquiv _ (frames b)
  letI : Nonempty (Frames F (Fin p → F) p t) := ⟨D⟩
  apply average_count _ (mix D)
  intro x
  let U := V.map (pull (W:=W) (pack D x))
  have hu : finrank F U ≤ r := (Submodule.finrank_map_le _ _).trans hV
  have hb := joint_bound b hp ht he hΔ hne U hu
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card] at hb
  have h : (fun B => missing (V.map (entries (mix D B x))) r Δ zero top) =
      bad U r Δ zero top := by
    funext B
    exact propext (by rw [mixed_table, bad_iff_missing])
  simpa only [h] using hb

/-- The full sample may include additional random choices. Disjoint
groups of contraction vectors are independent conditionally on the
complement. Different tests can use different decompositions of the
same sample space. -/
theorem with_complement {Ω C : Type*} [Fintype Ω] [Fintype C] [Fintype F] [Fintype M]
    (hp : 2 ≤ p) (ht : 2 ≤ t) (he : Even t) (hΔ : Δ ≤ p^(t/2-1))
    {top zero : Fin p} (hne : top ≠ zero)
    (split : Ω ≃ C × Vectors M p t)
    (V : C → Submodule F (Row F M W t))
    [∀ c, FiniteDimensional F (V c)] (hV : ∀ c, finrank F (V c) ≤ r)
    (event : Ω → Prop) [DecidablePred event]
    (h : ∀ ω, event ω →
      missing ((V (split ω).1).map (entries (split ω).2)) r Δ zero top) :
    (univ.filter event).card * Fintype.card F ^ (t/2) ≤ 2^(t-1) * Fintype.card Ω := by
  let fail := fun c x => missing ((V c).map (entries x)) r Δ zero top
  have ht' : (univ.filter event).card ≤
      (univ.filter (fun a : C × Vectors M p t => fail a.1 a.2)).card := by
    apply Finset.card_le_card_of_injOn split
    · intro ω hω
      exact mem_filter.mpr ⟨mem_univ _,h ω (mem_filter.mp hω).2⟩
    · exact split.injective.injOn
  apply le_trans (Nat.mul_le_mul_right _ ht')
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
  have hb := Finset.sum_le_sum (s:=univ) (fun c _ =>
    sampling_bound hp ht he hΔ hne (V c) (hV c))
  rw [Finset.sum_const, card_univ, smul_eq_mul] at hb
  rw [Fintype.card_congr split, Fintype.card_prod,
    ← mul_assoc, mul_comm (2^(t-1)), mul_assoc]
  simp only [Finset.card_filter] at hb
  exact hb


/-! ## Retaining both sides of a cut

Rank is the dimension of the row span. The selectors may repeat rows
or columns, so the conclusions include deleting any specified corner.
-/

section Corner

variable {I J I' J' : Type*}

def rows (A : I → J → F) : Submodule F (J → F) := Submodule.span F (Set.range A)

def cols (A : I → J → F) := rows (fun j i => A i j)

def preserves {K K' : Type*} (S : Submodule F (K → F)) (k : K' → K) : Prop :=
  ∀ x ∈ S, (∀ a, x (k a) = 0) → x = 0

theorem row_mem (A : I → J → F) (i : I) : A i ∈ rows A :=
  Submodule.subset_span ⟨i,rfl⟩

theorem functional_mem [Fintype J] (A : I → J → F) (φ : Dual F (J → F)) :
    (fun i => φ (A i)) ∈ cols A := by
  let b := Pi.basisFun F J
  have he : (fun i => φ (A i)) =
      ∑ j : J, φ (b j) • (fun i => A i j) := by
    funext i
    have h := congrArg φ (b.sum_repr (A i))
    rw [map_sum] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [map_smul, smul_eq_mul, b, Pi.basisFun_repr, mul_comm] using h.symm
  rw [he]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ j))

theorem selected_span [Fintype J] (A : I → J → F) (a : I' → I)
    (ha : preserves (cols A) a) : rows (A ∘ a) = rows A := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    have hz := ha _ (functional_mem A φ) (fun j =>
      (Submodule.mem_dualAnnihilator φ).mp hφ _ (row_mem (A ∘ a) j))
    exact congrFun hz i

def restrictCols (b : J' → J) : (J → F) →ₗ[F] (J' → F) where
  toFun x j := x (b j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Intersecting the retained rows and the retained columns preserves
rank. This proves the missing-corner rank step by a span argument. -/
theorem intersection_rank [Fintype J] (A : I → J → F) (a : I' → I) (b : J' → J)
    (ha : preserves (cols A) a) (hb : preserves (rows A) b) :
    finrank F (rows (fun i j => A (a i) (b j))) = finrank F (rows A) := by
  let f := (restrictCols (F:=F) b).domRestrict (rows A)
  have hf : Function.Injective f := by
    rw [←LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    exact (show x = 0 from Subtype.ext
      (hb x.val x.property (fun j => congrFun (LinearMap.mem_ker.mp hx) j)))
  have he : LinearMap.range f = rows (fun i j => A (a i) (b j)) := by
    have hr : LinearMap.range f = (rows A).map (restrictCols b) := by
      ext y
      rw [LinearMap.mem_range, Submodule.mem_map]
      exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩, fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩
    rw [hr, ←selected_span A a ha, rows, Submodule.map_span, ←Set.range_comp]
    rfl
  rw [←he,LinearMap.finrank_range_of_inj hf]

/-- Uniqueness of recovery from the two observed strips. It is enough
for the competing completion to obey the rank upper bound. -/
theorem corner_unique [Fintype J] (A B : I → J → F) (a : I' → I) (b : J' → J)
    (ha : preserves (cols A) a) (hb : preserves (rows A) b)
    (hr : finrank F (rows B) ≤ finrank F (rows A))
    (sameRows : ∀ i, A (a i) = B (a i))
    (sameCols : ∀ i j, A i (b j) = B i (b j)) :
    A = B := by
  have he : rows A = rows B := by
    apply Submodule.eq_of_le_of_finrank_le _ hr
    rw [←selected_span A a ha, show A ∘ a = B ∘ a from funext sameRows]
    exact Submodule.span_mono (Set.range_comp_subset_range _ _)
  funext i
  apply sub_eq_zero.mp
  apply hb
  · exact Submodule.sub_mem _ (row_mem _ _) (he.symm ▸ row_mem B i)
  intro j
  exact sub_eq_zero.mpr (sameCols i j)

end Corner


/-! ## The joint event with a successful pivot test -/

def lost (A : Submodule F (ArraySpace p t W)) (top : Fin p) : Prop :=
  ∃ x ∈ A, x ≠ 0 ∧ ∀ c, c ≠ (fun _ => top) → x c = 0

theorem surviving_rank (A : Submodule F (ArraySpace p t W))
    [FiniteDimensional F A] (zero : Fin p)
    (y : Fin r → W) (hy : LinearIndependent F y) (keep : Finset (Fin r))
    (hc : r - Δ ≤ keep.card)
    (hm : ∀ i ∈ keep, ∃ a ∈ A, a (fun _ => zero) = y i) :
    r - Δ ≤ finrank F (A.map (LinearMap.proj (fun _ => zero))) := by
  let e : keep → Fin r := Subtype.val
  have hi : LinearIndependent F (y ∘ e) := hy.comp e Subtype.val_injective
  have hs : Submodule.span F (Set.range (y ∘ e)) ≤
      A.map (LinearMap.proj (fun _ => zero)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hm i.val i.property
  have ht := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hi, Fintype.card_coe] at ht
  exact hc.trans ht

/-- At most Δ pivot rows are discarded. The remaining rows are present
in the all-zero submatrix. A successful pivot test and loss of rank on
deletion can then occur together only on the stated fraction of samples.
No conditioning on the success of the pivot test is used. -/
theorem pivot_and_loss {Ω C : Type*} [Fintype Ω] [Fintype C] [Fintype F] [Fintype M]
    (hp : 2 ≤ p) (ht : 2 ≤ t) (he : Even t) (hΔ : Δ ≤ p^(t/2-1))
    {top zero : Fin p} (hne : top ≠ zero)
    (split : Ω ≃ C × Vectors M p t)
    (V : C → Submodule F (Row F M W t))
    [∀ c, FiniteDimensional F (V c)] (hV : ∀ c, finrank F (V c) ≤ r)
    (y : Ω → Fin r → W) (keep : Finset (Fin r))
    (hc : r - Δ ≤ keep.card)
    (hm : ∀ ω, ∀ i ∈ keep, ∃ a ∈ (V (split ω).1).map (entries (split ω).2),
      a (fun _ => zero) = y ω i) :
    (univ.filter (fun ω => LinearIndependent F (y ω) ∧
      lost ((V (split ω).1).map (entries (split ω).2)) top)).card *
      Fintype.card F ^ (t/2) ≤ 2^(t-1) * Fintype.card Ω := by
  apply with_complement hp ht he hΔ hne split V hV
  intro ω h
  exact ⟨surviving_rank _ zero _ h.1 keep hc (hm ω),h.2⟩

/-- Union bound on one common sample space, allowing different even
block counts and different choices of retained rows in every test.
D is any upper bound for all half-block counts. -/
theorem simultaneous {Ω J : Type*} [Fintype Ω] [Fintype J] {Q D : ℕ}
    (fails : J → Ω → Prop) (t : J → ℕ) (ht : ∀ i, t i / 2 ≤ D)
    (h : ∀ i, (univ.filter (fails i)).card * Q^(t i/2) ≤
      2^(t i-1) * Fintype.card Ω) :
    (univ.filter (fun ω => ∃ i, fails i ω)).card * Q^D ≤
      (∑ i, 2^(t i-1) * Q^(D-t i/2)) * Fintype.card Ω := by
  have hu : univ.filter (fun ω => ∃ i, fails i ω) =
      univ.biUnion (fun i => univ.filter (fails i)) := by ext; simp
  rw [hu]
  apply le_trans (Nat.mul_le_mul_right _ Finset.card_biUnion_le)
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = (univ.filter (fails i)).card * Q^(t i/2) * Q^(D-t i/2) := by
      rw [mul_assoc, ←pow_add, Nat.add_sub_of_le (ht i)]
    _ ≤ _ := by
      rw [mul_right_comm (2^(t i-1))]
      exact Nat.mul_le_mul_right _ (h i)




/-! ## The two disjoint sets of changes -/

/-- Positions are numbered from zero. Thus positions 3 and 7 correspond
to the fourth and eighth changes in a group of eight. -/
def left (t : ℕ) := (Finset.range t).image (fun i => 8*i+3)
def right (t : ℕ) := (Finset.range t).image (fun i => 8*i+7)

theorem two_sets (t : ℕ) :
    (left t).card = t ∧ (right t).card = t ∧ Disjoint (left t) (right t) ∧
    left t ∪ right t ⊆ Finset.range (8*t) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold left
    rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega),card_range]
  · unfold right
    rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega),card_range]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    omega
  · intro x hx
    simp only [left,right,mem_union,mem_image,mem_range] at hx
    rw [mem_range]
    rcases hx with ⟨i,hi,h⟩|⟨i,hi,h⟩ <;> omega

/-- Every earlier restriction cuts out an initial segment of the
ordered changes. At most one in four positions is selected there. -/
theorem prefix_quarter (t k : ℕ) :
    4 * ((left t ∪ right t) ∩ Finset.range k).card ≤ k := by
  have hr (i : ℕ) (hi : i ∈ (left t ∪ right t) ∩ Finset.range k) :
      i%4 = 3 ∧ i < k := by
    simp only [left,right,mem_union,mem_image,mem_range,mem_inter] at hi
    rcases hi with ⟨(⟨x,hx,h⟩|⟨x,hx,h⟩),hk⟩ <;> omega
  have hc : ((left t ∪ right t) ∩ Finset.range k).card ≤
      (Finset.range (k/4)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i/4)
    · intro i hi
      have := hr i hi
      apply Finset.mem_range.mpr
      change i/4 < k/4
      omega
    · intro i hi j hj h
      have := hr i hi
      have := hr j hj
      dsimp at h
      omega
  rw [card_range] at hc
  omega

/-- The actual deletion allowance Δ = 2 t p^j for t = 8(j+2)
fits the small-subspace hypothesis in Lemma 5.3. -/
theorem deletion_allowance (hp : 2 ≤ p) (j : ℕ) :
    2 * (8*(j+2)) * p^j ≤ p^(8*(j+2)/2-1) := by
  have hu : 2*(8*(j+2)) ≤ 2^(3*j+7) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 3*(j+1)+7 = 3*j+7+3 by omega,pow_add]
      omega
  rw [show 8*(j+2)/2-1 = 3*j+7+j by omega, pow_add]
  exact Nat.mul_le_mul_right _ (hu.trans (Nat.pow_le_pow_left hp _))




/-- For each block give the list of pivots changing that block. -/
def retained (t : ℕ) (occurs : ℕ → Finset (Fin r)) :=
  (univ : Finset (Fin r)) \ (left t ∪ right t).biUnion occurs

theorem retained_count (t j : ℕ) (occurs : ℕ → Finset (Fin r))
    (h : ∀ i ∈ Finset.range (8*t), (occurs i).card ≤ p^j) :
    r - 2*t*p^j ≤ (retained t occurs).card := by
  obtain ⟨hl,hr,hd,hs⟩ := two_sets t
  have hc : ((left t ∪ right t).biUnion occurs).card ≤ 2*t*p^j := by
    apply le_trans Finset.card_biUnion_le
    have hb := Finset.sum_le_card_nsmul (left t ∪ right t) (fun i => (occurs i).card)
      (p^j) (fun i hi => h i (hs hi))
    rwa [smul_eq_mul, Finset.card_union_of_disjoint hd, hl, hr, ←two_mul] at hb
  rw [retained, Finset.card_sdiff_of_subset (Finset.subset_univ _),card_univ,Fintype.card_fin]
  exact Nat.sub_le_sub_left hc _

/-- Single stage of the maximal-cut argument, including the exact choice
of t and the deletion allowance derived from the incidence counts. -/
theorem stage {Ω C : Type*} [Fintype Ω] [Fintype C] [Fintype F] [Fintype M]
    (hp : 2 ≤ p) (j : ℕ) (ht : t = 8*(j+2)) {top zero : Fin p} (hne : top ≠ zero)
    (split : Ω ≃ C × Vectors M p t)
    (V : C → Submodule F (Row F M W t))
    [∀ c, FiniteDimensional F (V c)] (hV : ∀ c, finrank F (V c) ≤ r)
    (y : Ω → Fin r → W) (occurs : ℕ → Finset (Fin r))
    (hc : ∀ i ∈ Finset.range (8*t), (occurs i).card ≤ p^j)
    (hm : ∀ ω, ∀ i ∈ retained t occurs, ∃ a ∈ (V (split ω).1).map (entries (split ω).2),
      a (fun _ => zero) = y ω i) :
    (univ.filter (fun ω => LinearIndependent F (y ω) ∧
      lost ((V (split ω).1).map (entries (split ω).2)) top)).card *
      Fintype.card F ^ (t/2) ≤ 2^(t-1) * Fintype.card Ω := by
  have he : Even t := ⟨4*(j+2),by omega⟩
  have hΔ : 2*t*p^j ≤ p^(t/2-1) := by rw [ht]; exact deletion_allowance hp j
  exact pivot_and_loss hp (by omega) he hΔ hne split V hV y _
    (retained_count t j occurs hc) hm

end TensorLimits.Projection

