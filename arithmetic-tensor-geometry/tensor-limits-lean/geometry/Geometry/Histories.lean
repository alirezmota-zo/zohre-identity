import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite counts for Lemma 5.3

Uniform choices are counted without division. The states can include the
current subspace and the index of the next factor. This permits adaptive
changes in the distribution of the surviving dimension.
-/

noncomputable section
namespace TensorLimits.Histories
open Module Finset

section Process
variable {S A : Type*} (options : Finset A) (dim : S → ℕ) (step : S → A → S)

def live : ℕ → S → ℕ
  | 0, s => if 0 < dim s then 1 else 0
  | n+1, s => ∑ a ∈ options, live n (step s a)

def heavy (p : ℕ) (s : S) := options.filter (fun a => dim s < p * dim (step s a))

theorem live_le (n : ℕ) (s : S) :
    live options dim step n s ≤ options.card ^ n := by
  induction n generalizing s with
  | zero => simp only [live, pow_zero]; split <;> omega
  | succ n ih =>
    rw [live, pow_succ']
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul options
      (fun a => live options dim step n (step s a)) (options.card ^ n) (fun a _ => ih _)

variable {options dim step}

theorem live_empty (mono : ∀ s, ∀ a ∈ options, dim (step s a) ≤ dim s)
    (n : ℕ) {s : S} (h : dim s = 0) : live options dim step n s = 0 := by
  induction n generalizing s with
  | zero => simp [live, h]
  | succ n ih =>
    rw [live]
    apply sum_eq_zero
    intro a ha
    exact ih (Nat.eq_zero_of_le_zero ((mono s a ha).trans h.le))

/-- A path starting at dimension strictly below p^d must have at least
a heavy steps in n steps if d+a=n+1 and it finishes at positive dimension.
Each such path is charged Q^a. The two branches pay for the factor 2. -/
theorem weighted_count {p Q : ℕ}
    (mono : ∀ s, ∀ x ∈ options, dim (step s x) ≤ dim s)
    (rare : ∀ s, (heavy options dim step p s).card * Q ≤ options.card)
    {n d a : ℕ} (balance : d+a = n+1) {s : S} (hs : dim s < p^d) :
    live options dim step n s * Q^a ≤ (2*options.card)^n := by
  induction n generalizing s d a with
  | zero =>
    cases a with
    | zero => simp only [live, pow_zero, mul_one]; split <;> omega
    | succ a =>
      have hd : d = 0 := by omega
      rw [hd, pow_zero] at hs
      rw [live_empty mono _ (show dim s = 0 by omega), zero_mul]
      exact Nat.zero_le _
  | succ n ih =>
    cases d with
    | zero =>
      rw [pow_zero] at hs
      rw [live_empty mono _ (show dim s = 0 by omega), zero_mul]
      exact Nat.zero_le _
    | succ d =>
      cases a with
      | zero =>
        rw [pow_zero, mul_one]
        exact (live_le ..).trans (Nat.pow_le_pow_left (by omega) _)
      | succ a =>
        let B := (2*options.card)^n
        let f := fun x => live options dim step n (step s x)
        let H := fun x => dim s < p * dim (step s x)
        have hi : (∑ x ∈ options with H x, f x) * Q^(a+1) ≤ options.card * B := by
          rw [pow_succ, ←mul_assoc, Finset.sum_mul]
          have hc : (options.filter H).card * Q ≤ options.card := rare s
          have hb : (∑ x ∈ options with H x, f x * Q^a) ≤ (options.filter H).card * B := by
            refine (sum_le_card_nsmul _ _ B ?_).trans_eq (by simp)
            intro x hx
            have h := mono s x (mem_filter.mp hx).1
            exact ih (d := d+1) (a := a) (by omega) (h.trans_lt hs)
          exact (Nat.mul_le_mul_right Q hb).trans (by
            rw [mul_right_comm]; exact Nat.mul_le_mul_right B hc)
        have lo : (∑ x ∈ options with ¬ H x, f x) * Q^(a+1) ≤ options.card * B := by
          rw [Finset.sum_mul]
          refine (sum_le_card_nsmul _ _ B ?_).trans ?_
          · intro x hx
            have h := le_of_not_gt (mem_filter.mp hx).2
            rw [pow_succ'] at hs
            have hlt := Nat.lt_of_mul_lt_mul_left (h.trans_lt hs)
            exact ih (d := d) (a := a+1) (by omega) hlt
          · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_filter_le ..)
        rw [live, ← Finset.sum_filter_add_sum_filter_not options H f, add_mul, pow_succ' (2*options.card)]
        exact (Nat.add_le_add hi lo).trans_eq (by dsimp [B]; ring)

end Process


section Histories
variable {S A : Type*} [Fintype A] (step : S → A → S)

def finish : (n : ℕ) → S → (Fin n → A) → S
  | 0, s, _ => s
  | n+1, s, f => finish n (step s (f 0)) (Fin.tail f)

theorem sum_histories {n : ℕ} (f : (Fin (n+1) → A) → ℕ) :
    (∑ w, f w) = ∑ a : A, ∑ t : Fin n → A, f (Fin.cons a t) := by
  rw [←Fintype.sum_prod_type' (fun a t => f (Fin.cons a t))]
  exact (Fintype.sum_equiv (Fin.consEquiv (n:=n) (fun _ => A)) _ _ (fun _ => rfl)).symm

theorem live_count (dim : S → ℕ) (n : ℕ) (s : S) :
    (∑ w : Fin n → A, if 0 < dim (finish step n s w) then 1 else 0) =
      live univ dim step n s := by
  induction n generalizing s with
  | zero => simp [finish,live]; split <;> simp
  | succ n ih =>
    rw [sum_histories, live]
    apply sum_congr rfl
    intro x _
    simpa only [finish, Fin.cons_zero, Fin.tail_cons] using ih (step s x)

variable {step} {dim : S → ℕ}

/-- First choice and the later choices use independent uniform draws.
The event may examine all choices jointly. In particular no conditional
independence is required of the high-rank projection event. -/
theorem joint_count {p Q n h Δ : ℕ} (hp : 2 ≤ p)
    (he : n+1 = 2*(h+1)) (hd : Δ ≤ p^h)
    (mono : ∀ s x, dim (step s x) ≤ dim s)
    (rare : ∀ s, (heavy univ dim step p s).card * Q ≤ Fintype.card A)
    (first : A → S)
    (event : (Fin (n+1) → A) → Prop) [DecidablePred event]
    (initial : ∀ w, event w → dim (first (w 0)) ≤ Δ)
    (final : ∀ w, event w → 0 < dim (finish step n (first (w 0)) (Fin.tail w))) :
    (univ.filter event).card * Q^(h+1) ≤ 2^n * (Fintype.card A)^(n+1) := by
  rw [card_filter, sum_histories, Finset.sum_mul]
  have hrare : ∀ s, (heavy univ dim step p s).card * Q ≤ (univ : Finset A).card :=
    by simpa using rare
  refine (sum_le_card_nsmul _ _ ((2*Fintype.card A)^n) ?_).trans_eq ?_
  · intro x _
    by_cases hx : dim (first x) ≤ Δ
    · have lt : dim (first x) < p^(h+1) :=
        (hx.trans hd).trans_lt (pow_lt_pow_right₀ (by omega) (by omega))
      have hbound := weighted_count mono' hrare (a:=h+1) (d:=h+1) (n:=n) (by omega) lt
      rw [card_univ, ←live_count] at hbound
      refine le_trans (Nat.mul_le_mul_right _ (sum_le_sum ?_)) hbound
      intro t _
      split
      next hw =>
        have hl := final _ hw
        simp only [Fin.cons_zero, Fin.tail_cons] at hl
        simp [hl]
      next => exact Nat.zero_le _
    · have hnone (t : Fin n → A) : ¬event (Fin.cons x t) := by
        intro hw
        exact hx (by simpa only [Fin.cons_zero] using initial _ hw)
      simp [hnone]
  · rw [smul_eq_mul, card_univ, mul_pow, pow_succ (Fintype.card A)]
    ring
where
  mono' : ∀ s, ∀ a ∈ (univ : Finset A), dim (step s a) ≤ dim s := fun s a _ => mono s a

end Histories


section Dimensions
variable {F E W : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

omit [FiniteDimensional F W] in
/-- The image of the first intersection is inside the kernel of the
all-zero projection, so rank-nullity gives the starting bound. -/
theorem first_rank {r Δ : ℕ} (V : Submodule F E) (U : Submodule F V)
    (proj : V →ₗ[F] W) (hV : finrank F V ≤ r)
    (hu : U ≤ LinearMap.ker proj) (hp : r-Δ ≤ finrank F (LinearMap.range proj)) :
    finrank F U ≤ Δ := by
  have h := Submodule.finrank_mono hu
  have := proj.finrank_range_add_finrank_ker
  omega

/-- Direct sums cannot use more dimension than the current space. -/
theorem sum_of_independent {ι : Type*} (U : ι → Submodule F W)
    (indep : iSupIndep U) (I : Finset ι) :
    ∑ i ∈ I, finrank F (U i) = finrank F (I.sup U : Submodule F W) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
  | @insert i I hi ih =>
    have hd : Disjoint (U i) (I.sup U) := by
      rw [Finset.sup_eq_iSup]
      exact indep.disjoint_biSup (y:=(I : Set ι)) hi
    have he := Submodule.finrank_sup_add_finrank_inf_eq (U i) (I.sup U)
    rw [hd.eq_bot, finrank_bot, add_zero] at he
    rw [Finset.sum_insert hi, ih, Finset.sup_insert, he]

theorem sum_le_dim {ι : Type*} [Fintype ι] (U : ι → Submodule F W)
    (indep : iSupIndep U) (V : Submodule F W) (hu : ∀ i, U i ≤ V) :
    ∑ i, finrank F (U i) ≤ finrank F V := by
  rw [sum_of_independent U indep]
  exact Submodule.finrank_mono (Finset.sup_le (fun i _ => hu i))

omit [FiniteDimensional F E] in
/-- The lines retaining more than a 1/p fraction cannot span the
p-dimensional factor, since a basis would exceed the dimension budget. -/
theorem heavy_span_ne_top [Fintype E] {p : ℕ} (hp : 0 < p) (hd : finrank F E = p)
    (d : E → ℕ) (r : ℕ)
    (budget : ∀ b : Basis (Fin p) F E, (∑ i, d (b i)) ≤ r) :
    Submodule.span F {x : E | r < p * d x} ≠ ⊤ := by
  classical
  intro h
  obtain ⟨B,hB,hspan,hi⟩ := exists_linearIndependent F {x : E | r < p*d x}
  rw [h] at hspan
  have hsp : ⊤ ≤ Submodule.span F (Set.range (Subtype.val : B → E)) := by
    have hr : Set.range (Subtype.val : B → E) = B := by ext; simp
    rw [hr, hspan]
  let b := Basis.mk hi hsp
  have hc : Fintype.card B = p := (finrank_eq_card_basis b).symm.trans hd
  let e := Fintype.equivFinOfCardEq hc
  let c := b.reindex e
  have hm (i : Fin p) : r < p*d (c i) := by
    simpa only [c, Basis.reindex_apply, b, Basis.mk_apply] using
      (show r < p*d ((e.symm i).val) from hB (e.symm i).property)
  haveI : NeZero p := ⟨hp.ne'⟩
  have hl : (∑ _ : Fin p, r) < ∑ i : Fin p, p*d (c i) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hm i)
  rw [←Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hl
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left p (budget c))) hl

theorem count_space [Fintype F] [Fintype E] : Fintype.card E = Fintype.card F ^ finrank F E := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_congr (finBasis F E).equivFun.toEquiv


theorem proper_small [Fintype F] [Fintype E] [DecidableEq E]
    (U : Submodule F E) (hu : U ≠ ⊤) (T : Finset E)
    (ht : ∀ x ∈ T, x ∈ U) (hz : (0:E) ∉ T) :
    T.card * Fintype.card F ≤ (univ.erase (0:E)).card := by
  classical
  letI : Fintype U := Fintype.ofFinite _
  have hs : (insert (0:E) T).card ≤ Fintype.card U := by
    have he : ∀ x ∈ insert (0:E) T, x ∈ U := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact U.zero_mem
      · exact ht x h
    rw [←Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun x => (⟨x.val, he _ x.property⟩ : U))
      (fun x y h => Subtype.ext (congrArg (fun u : U => (u:E)) h))
  rw [card_insert_of_notMem hz] at hs
  have hc : Fintype.card U * Fintype.card F ≤ Fintype.card E := by
    rw [count_space (F:=F) (E:=U), count_space (F:=F) (E:=E), ← pow_succ]
    exact Nat.pow_le_pow_right (Fintype.card_pos) (Submodule.finrank_lt hu)
  have hm := (Nat.mul_le_mul_right _ hs).trans hc
  rw [add_mul, one_mul] at hm
  rw [card_erase_of_mem (mem_univ _),card_univ]
  have := Fintype.one_lt_card (α:=F)
  omega

omit [FiniteDimensional F E] in
theorem transport_nonzero [Fintype E] {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : E ≃ₗ[F] E, g x = y := by
  classical
  have ix : LinearIndepOn F id {x} := .singleton hx
  have iy : LinearIndepOn F id {y} := .singleton hy
  let ax : ix.extend (Set.subset_univ {x}) :=
    ⟨x,ix.subset_extend (Set.subset_univ {x}) (Set.mem_singleton _)⟩
  let ay : iy.extend (Set.subset_univ {y}) :=
    ⟨y,iy.subset_extend (Set.subset_univ {y}) (Set.mem_singleton _)⟩
  let e := Fintype.equivOfCardEq ((finrank_eq_card_basis (Basis.extend ix)).symm.trans
    (finrank_eq_card_basis (Basis.extend iy)))
  let f := e.trans (Equiv.swap (e ax) ay)
  have hf : f ax = ay := by simp [f]
  refine ⟨(Basis.extend ix).equiv (Basis.extend iy) f, ?_⟩
  have he := Basis.equiv_apply (Basis.extend ix) ax (Basis.extend iy) f
  rw [hf, Basis.extend_apply_self, Basis.extend_apply_self] at he
  exact he

variable [Fintype E] [Fintype (E ≃ₗ[F] E)]

omit [FiniteDimensional F E] in
theorem fibers_equal [DecidableEq E] (v : E) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (univ.filter fun g : E ≃ₗ[F] E => g v = x).card =
    (univ.filter fun g : E ≃ₗ[F] E => g v = y).card := by
  obtain ⟨e,he⟩ := transport_nonzero (F:=F) hx hy
  refine Finset.card_bij' (fun g _ => g.trans e) (fun g _ => g.trans e.symm) ?_ ?_ ?_ ?_
  · intro g h
    simp [(mem_filter.mp h).2, he]
  · intro g h
    simp [(mem_filter.mp h).2, ←he]
  · intro g _
    ext z
    simp
  · intro g _
    ext z
    simp


omit [FiniteDimensional F E] in
theorem uniform_image [DecidableEq E] {v : E} (hv : v ≠ 0) (T : Finset E) (hT : (0:E) ∉ T) :
    (univ.filter fun g : E ≃ₗ[F] E => g v ∈ T).card =
      T.card * (univ.filter fun g : E ≃ₗ[F] E => g v = v).card := by
  classical
  let S := univ.filter fun g : E ≃ₗ[F] E => g v ∈ T
  have hm : Set.MapsTo (fun g : E ≃ₗ[F] E => g v) (↑S) (↑T) :=
    fun _ h => (mem_filter.mp h).2
  rw [card_eq_sum_card_fiberwise hm, ←smul_eq_mul, ←sum_const]
  apply sum_congr rfl
  intro x hx
  have h : S.filter (fun g => g v = x) =
      univ.filter (fun g : E ≃ₗ[F] E => g v = x) := by
    ext g
    simp [S]
    intro h
    rwa [h]
  rw [h]
  exact fibers_equal v (fun h => hT (h ▸ hx)) hv

variable [Fintype F]

/-- A uniform change of basis has at most 1 / |F| probability of
retaining more than 1 / p of the dimension. -/
theorem rare_basis {p : ℕ} (hp : 0 < p) (hd : finrank F E = p)
    (d : E → ℕ) (r : ℕ) {v : E} (hv : v ≠ 0)
    (budget : ∀ b : Basis (Fin p) F E, (∑ i, d (b i)) ≤ r) :
    (univ.filter fun g : E ≃ₗ[F] E => r < p * d (g v)).card * Fintype.card F ≤
      Fintype.card (E ≃ₗ[F] E) := by
  classical
  let U := Submodule.span F {x : E | r < p*d x}
  let N := univ.erase (0:E)
  let T := N.filter (fun x => r < p*d x)
  have hz : ∀ g : E ≃ₗ[F] E, g v ≠ 0 :=
    fun g h => hv (g.injective (h.trans (map_zero g).symm))
  have ht : T.card * Fintype.card F ≤ N.card := by
    apply proper_small U (heavy_span_ne_top hp hd d r budget)
    · intro x hx
      exact Submodule.subset_span (mem_filter.mp hx).2
    · simp [T,N]
  have hf := uniform_image (F:=F) hv T (by simp [T,N])
  have hg := uniform_image (F:=F) hv N (by simp [N])
  have he : (univ.filter fun g : E ≃ₗ[F] E => g v ∈ T) =
      (univ.filter fun g : E ≃ₗ[F] E => r < p * d (g v)) := by ext; simp [T,N,hz]
  have he' : (univ.filter fun g : E ≃ₗ[F] E => g v ∈ N) = univ := by ext; simp [N,hz]
  rw [he] at hf
  rw [he', card_univ] at hg
  rw [hf, hg, mul_right_comm]
  exact Nat.mul_le_mul_right _ ht


end Dimensions

section Slices
variable {F E W I : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup W] [Module F W]

/-- For one factor, every slice along that factor must lie in the same line. -/
def axis (f : I → W →ₗ[F] E) (x : E) : Submodule F W :=
  ⨅ i, (F ∙ x).comap (f i)

theorem axis_independent {p : ℕ} (b : Basis (Fin p) F E) (f : I → W →ₗ[F] E)
    (sep : ∀ y, (∀ i, f i y = 0) → y = 0) :
    iSupIndep (fun j => axis f (b j)) := by
  rw [iSupIndep_def]
  intro j
  rw [Submodule.disjoint_def]
  intro y hy hz
  apply sep y
  intro i
  have hi := (iSupIndep_def.mp b.linearIndependent.iSupIndep_span_singleton) j
  apply Submodule.disjoint_def.mp hi
  · exact (Submodule.mem_iInf _).mp hy i
  · have hle : (⨆ k, ⨆ (_ : k ≠ j), axis f (b k)) ≤
        (⨆ k, ⨆ (_ : k ≠ j), F ∙ b k).comap (f i) := by
      apply iSup_le
      intro k
      apply iSup_le
      intro hk
      exact le_trans (iInf_le _ i) (Submodule.comap_mono (le_iSup_of_le k (le_iSup_of_le hk le_rfl)))
    exact hle hz

abbrev State (F W : Type*) [Field F] [AddCommGroup W] [Module F W] :=
  ℕ × Submodule F W

def rankNow (s : State F W) := finrank F s.2

def next (f : ℕ → I → W →ₗ[F] E) (v : E) (s : State F W) (g : E ≃ₗ[F] E) :
    State F W := (s.1+1, s.2 ⊓ axis (f s.1) (g v))

theorem finish_mem (f : ℕ → I → W →ₗ[F] E) (v : E) (n : ℕ) (s : State F W)
    (w : Fin n → E ≃ₗ[F] E) (y : W) (hy : y ∈ s.2)
    (hw : ∀ j, y ∈ axis (f (s.1+j.val)) (w j v)) :
    y ∈ (finish (next f v) n s w).2 := by
  induction n generalizing s with
  | zero => exact hy
  | succ n ih =>
    rw [finish]
    apply ih
    · exact Submodule.mem_inf.mpr ⟨hy,by simpa [next] using hw 0⟩
    · intro j
      change y ∈ axis (f (s.1+1+j.val)) (w j.succ v)
      rw [show s.1+1+j.val = s.1+j.succ.val by simp only [Fin.val_succ]; omega]
      exact hw _

variable [FiniteDimensional F W]

theorem rank_nonincreasing (f : ℕ → I → W →ₗ[F] E) (v : E) (s : State F W)
    (g : E ≃ₗ[F] E) : rankNow (next f v s g) ≤ rankNow s :=
  Submodule.finrank_mono inf_le_left

theorem first_step {Y : Type*} [AddCommGroup Y] [Module F Y]
    {r Δ : ℕ} (V U : Submodule F W) (proj : V →ₗ[F] Y) (hV : finrank F V ≤ r)
    (hU : ∀ y : V, y.val ∈ U → proj y = 0)
    (hp : r - Δ ≤ finrank F (LinearMap.range proj)) :
    finrank F (V ⊓ U : Submodule F W) ≤ Δ := by
  have hle : U.comap V.subtype ≤ LinearMap.ker proj :=
    fun y hy => LinearMap.mem_ker.mpr (hU y hy)
  have hm := Submodule.finrank_map_le V.subtype (U.comap V.subtype)
  rw [Submodule.map_comap_eq, Submodule.range_subtype] at hm
  exact hm.trans (first_rank V _ proj hV hle hp)

variable [Fintype F] [Fintype E] [Fintype (E ≃ₗ[F] E)] [FiniteDimensional F E]

theorem rare_step {p : ℕ} (hp : 0 < p) (hd : finrank F E = p)
    (f : ℕ → I → W →ₗ[F] E) (sep : ∀ j y, (∀ i, f j i y = 0) → y = 0)
    (v : E) (hv : v ≠ 0) (s : State F W) :
    (heavy univ rankNow (next f v) p s).card * Fintype.card F ≤
      Fintype.card (E ≃ₗ[F] E) := by
  apply rare_basis hp hd (fun x => finrank F (s.2 ⊓ axis (f s.1) x : Submodule F W))
    (rankNow s) hv
  intro b
  apply sum_le_dim (fun i => s.2 ⊓ axis (f s.1) (b i)) _ s.2 (fun _ => inf_le_left)
  exact (axis_independent b _ (sep s.1)).mono (fun _ => inf_le_right)


open scoped Classical

/-- Joint rank and non-injectivity event in Lemma 5.3, with t = n+1 = 2(h+1).
The first family of maps gives the all-zero projection, the second
the coordinates retained after deleting the top entry. The hypotheses
on these maps specify only how their kernels interact with slices.
The numerator 2^n saves a factor of two over 2^t. -/
theorem projection_deletion_bound {Y Z : Type*} [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
    {p n h r Δ : ℕ} (hp : 2 ≤ p) (hd : finrank F E = p)
    (he : n+1 = 2*(h+1)) (hΔ : Δ ≤ p^h)
    (f : ℕ → I → W →ₗ[F] E) (sep : ∀ j y, (∀ i, f j i y = 0) → y = 0)
    (v : E) (hv : v ≠ 0) (V : Submodule F W) (hV : finrank F V ≤ r)
    (proj : (Fin (n+1) → E ≃ₗ[F] E) → V →ₗ[F] Y)
    (del : (Fin (n+1) → E ≃ₗ[F] E) → V →ₗ[F] Z)
    (hpj : ∀ w, ∀ y : V, y.val ∈ axis (f 0) (w 0 v) → proj w y = 0)
    (hdel : ∀ w, ∀ y : V, del w y = 0 → ∀ j, y.val ∈ axis (f j.val) (w j v)) :
    (univ.filter fun w => r - Δ ≤ finrank F (LinearMap.range (proj w)) ∧
      ¬Function.Injective (del w)).card * Fintype.card F ^ (h+1) ≤
      2^n * Fintype.card (E ≃ₗ[F] E) ^ (n+1) := by
  let s₀ : State F W := (0,V)
  apply joint_count hp he hΔ (rank_nonincreasing f v)
    (rare_step (by omega) hd f sep v hv) (next f v s₀)
  · intro w hw
    exact first_step V _ (proj w) hV (hpj w) hw.1
  · intro w hw
    have hne : LinearMap.ker (del w) ≠ ⊥ := fun h => hw.2 (LinearMap.ker_eq_bot.mp h)
    obtain ⟨y,hy,hny⟩ := (Submodule.ne_bot_iff _).mp hne
    have hy' := hdel w y (LinearMap.mem_ker.mp hy)
    have hend : y.val ∈ (finish (next f v) (n+1) s₀ w).2 :=
      finish_mem f v _ s₀ w y.val y.property (by simpa [s₀] using hy')
    have hpos : (finish (next f v) (n+1) s₀ w).2 ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨y.val,hend,fun h => hny (Subtype.ext h)⟩
    have lt := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hpos)
    rw [finrank_bot] at lt
    exact lt

end Slices
end TensorLimits.Histories

