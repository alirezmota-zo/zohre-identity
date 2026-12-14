import Geometry.DigitGraphFinal
import Mathlib.Data.Real.Archimedean

/-! Real pointwise tolerances for Theorem 9.7. Each graph still uses
rational coefficients and parameter values. The two rational thresholds
give inclusions on every fixed graph, before either maximum is taken. -/
namespace TensorLimits.RealDigits
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount
open TensorLimits.Rounding
open scoped Classical
noncomputable section

/-- Real error tolerance about an integer lift of a Boolean label. -/
def RealReads (q : ℚ) (b : Bool) (w : ℤ) (K : ℝ) : Prop :=
  ∃ g : ℤ, |(q : ℝ) - (((if b then 1 else 0)+w*g : ℤ) : ℝ)| ≤ 1/K

theorem to_256 {q : ℚ} {b : Bool} {w : ℤ} {K : ℝ} (hk : 256 ≤ K)
    (h : RealReads q b w K) : TensorLimits.Rounding.Reads q b w 256 := by
  obtain ⟨g,hg⟩ := h
  have he := abs_le.mp (hg.trans (one_div_le_one_div_of_le (by norm_num) hk))
  push_cast at he
  refine ⟨g,?_,?_⟩
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    cases b <;> simpa using he.1
  · apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    cases b <;> simpa using he.2

theorem of_ceil {q : ℚ} {b : Bool} {w : ℤ} {K : ℝ} (hk : 0 < K)
    (h : Reads q b w (⌈K⌉₊ : ℚ)) : RealReads q b w K := by
  obtain ⟨g,hl,hr⟩ := h
  refine ⟨g,le_trans ?_ (one_div_le_one_div_of_le hk (Nat.le_ceil K))⟩
  have hl' := (Rat.cast_le (K:=ℝ)).mpr hl
  have hr' := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at hl' hr' ⊢
  apply abs_le.mpr
  cases b <;> simpa using And.intro hl' hr'

variable {E I : Type} {d D S b r m : ℕ} {g : Graph (Fin d) E I} {w : ℤ} {K : ℝ}

def complete (G : DAG g) (k : E → ℚ) (mask : Fin D → E → Bool) (w : ℤ) (K : ℝ)
    (b r : ℕ) : Set (Fin D → Bool) :=
  {F | ∃ x : I → ℚ, AtDepth g k x r ∧ ∀ a, ∃ f : Fin d → ℚ,
    Circuit G (masked k mask a) x f ∧ Grid b (f g.root) ∧ RealReads (f g.root) (F a) w K}

theorem sandwich (G : DAG g) (k : E → ℚ) (mask : Fin D → E → Bool) (b r : ℕ)
    (w : ℤ) (hk : 256 ≤ K) :
    DigitGraph.complete G k mask w (⌈K⌉₊ : ℚ) b r ⊆ complete G k mask w K b r ∧
    complete G k mask w K b r ⊆ DigitGraph.complete G k mask w 256 b r := by
  constructor
  · rintro F ⟨x,hx,h⟩
    refine ⟨x,hx,fun i => ?_⟩
    obtain ⟨f,hf,hg,hr⟩ := h i
    exact ⟨f,hf,hg,of_ceil (lt_of_lt_of_le (by norm_num) hk) hr⟩
  · rintro F ⟨x,hx,h⟩
    refine ⟨x,hx,fun i => ?_⟩
    obtain ⟨f,hf,hg,hr⟩ := h i
    exact ⟨f,hf,hg,to_256 hk hr⟩

open DigitGraph (scale)

def realizable (D S b r : ℕ) (w : ℤ) (K : ℝ) : Set (Set (Fin D → Bool)) :=
  {T | ∃ d ≤ S, ∃ (E I : Type) (_ : Fintype E) (_ : Fintype I)
    (g : Graph (Fin d) E I) (G : DAG g) (k : E → ℚ) (mask : Fin D → E → Bool),
    (∀ e, Valuation (k e) 0) ∧ T = complete G k mask w K b r}

def counts (D S b r : ℕ) (w : ℤ) (K : ℝ) : Set ℕ :=
  {n | ∃ T ∈ realizable D S b r w K, T.ncard = n}

def shattered (D S b r : ℕ) (w : ℤ) (K : ℝ) : Set ℕ :=
  {j | ∃ T ∈ realizable D S b r w K, ∃ v : Fin j ↪ Fin D,
    ∀ f : Fin j → Bool, ∃ F ∈ T, ∀ i, F (v i) = f i}

theorem transfer_lower (hk : 256 ≤ K) (hm : m ∈ DigitGraph.shattered D S b r w (⌈K⌉₊ : ℚ)) :
    m ∈ shattered D S b r w K := by
  obtain ⟨T,⟨d,hd,E,I,fe,fi,g,G,k,mask,hu,rfl⟩,v,hv⟩ := hm
  refine ⟨_,⟨d,hd,E,I,fe,fi,g,G,k,mask,hu,rfl⟩,v,fun f => ?_⟩
  obtain ⟨F,hf,he⟩ := hv f
  exact ⟨F,(sandwich G k mask b r w hk).1 hf,he⟩

theorem bounded_counts (hs : 1 ≤ S) (he : w%2 = 0) (hk : 256 ≤ K) :
    ∀ n ∈ counts D S b r w K, n ≤ 2^(76*scale D S b r) := by
  rintro n ⟨T,⟨d,hd,E,I,fe,fi,g,G,k,mask,hu,rfl⟩,rfl⟩
  exact (Set.ncard_le_ncard (sandwich G k mask b r w hk).2).trans
    (DigitGraph.complete_cap G k hu mask b r hs hd he (by norm_num))

theorem shattered_count (hm : m ∈ shattered D S b r w K) :
    ∃ n ∈ counts D S b r w K, 2^m ≤ n := by
  obtain ⟨T,hT,v,hv⟩ := hm
  exact ⟨T.ncard,⟨T,hT,rfl⟩,DigitGraph.shattering_implies_count T v hv⟩

/-- The two maxima for complete readings, at a real reciprocal tolerance. -/
theorem theorem_9_7 (w : ℤ) (K : ℝ) (hw : 2 ≤ w) (he : w%2 = 0) (hk : 256 ≤ K) :
    ∃ c : ℕ, 0 < c ∧ ∀ D S b r, 4 ≤ S →
      ∃ v n, IsGreatest (shattered D S b r w K) v ∧ IsGreatest (counts D S b r w K) n ∧
        scale D S b r ≤ c*v ∧ v ≤ 76*scale D S b r ∧
        2^v ≤ n ∧ n ≤ 2^(76*scale D S b r) := by
  have hl : 2 < (⌈K⌉₊ : ℝ) := (lt_of_lt_of_le (by norm_num) hk).trans_le (Nat.le_ceil _)
  obtain ⟨c,hc,hq⟩ := DigitGraph.theorem_9_7 w (⌈K⌉₊ : ℚ) hw he (by exact_mod_cast hl)
  refine ⟨c,hc,?_⟩
  intro D S b r hs
  obtain ⟨m,_,hm,_,hm',_⟩ := hq D S b r hs
  have h := transfer_lower hk hm.1
  have hn := bounded_counts (D:=D) (b:=b) (r:=r) (S:=S) (by omega) he hk
  have hv (j : ℕ) (hj : j ∈ shattered D S b r w K) : j ≤ 76*scale D S b r := by
    obtain ⟨n,hn',h'⟩ := shattered_count hj
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (h'.trans (hn _ hn'))
  obtain ⟨v,vmax⟩ := DigitGraph.greatest _ _ hv ⟨m,h⟩
  obtain ⟨j,hj,hv'⟩ := shattered_count vmax.1
  obtain ⟨n,nmax⟩ := DigitGraph.greatest _ _ hn ⟨j,hj⟩
  exact ⟨v,n,vmax,nmax,hm'.trans (Nat.mul_le_mul_left _ (vmax.2 h)),
    hv _ vmax.1,hv'.trans (nmax.2 hj),hn _ nmax.1⟩


/-- The upper bound allows an even modulus and a real tolerance chosen
separately at each requested position, even after the target is given. -/
theorem partial_cap [Fintype I] [Fintype E] (G : DAG g) (k : E → ℚ)
    (hu : ∀ e, Valuation (k e) 0) (mask : Fin D → E → Bool) (b r : ℕ)
    (hs : 1 ≤ S) (hd : d ≤ S) (m : ℕ) (v : Fin m → Fin D)
    (h : ∀ t : Fin m → Bool, ∃ (x : I → ℚ) (f : Fin D → Fin d → ℚ), AtDepth g k x r ∧
      (∀ a, Circuit G (masked k mask a) x (f a)) ∧ (∀ a, Grid b (f a g.root)) ∧
      ∀ i, ∃ (w : ℤ) (K : ℝ), w%2 = 0 ∧ 256 ≤ K ∧ RealReads (f (v i) g.root) (t i) w K) :
    m ≤ 76*scale D S b r := by
  apply DigitGraph.partial_cap G k hu mask b r hs hd m v
  intro t
  obtain ⟨x,f,hx,hf,hg,ht⟩ := h t
  refine ⟨x,f,hx,hf,hg,fun i => ?_⟩
  obtain ⟨w,K,hw,hk,he⟩ := ht i
  exact ⟨w,256,hw,by norm_num,to_256 hk he⟩

/-- Even the grid may be imposed only on the requested subset. -/
theorem restricted_cap [Fintype I] [Fintype E] (G : DAG g) (k : E → ℚ)
    (hu : ∀ e, Valuation (k e) 0) (mask : Fin D → E → Bool) (b r : ℕ)
    (hs : 1 ≤ S) (hd : d ≤ S) (m : ℕ) (v : Fin m ↪ Fin D)
    (h : ∀ t : Fin m → Bool, ∃ (x : I → ℚ) (f : Fin m → Fin d → ℚ), AtDepth g k x r ∧
      (∀ a, Circuit G (masked k mask (v a)) x (f a)) ∧ (∀ a, Grid b (f a g.root)) ∧
      ∀ i, ∃ (w : ℤ) (K : ℝ), w%2 = 0 ∧ 256 ≤ K ∧ RealReads (f i g.root) (t i) w K) :
    m ≤ 76*scale D S b r := by
  have hm : m ≤ D := by simpa using Fintype.card_le_of_injective _ v.injective
  exact (partial_cap G k hu (mask ∘ v) b r hs hd m id h).trans
    (Nat.mul_le_mul_left 76 (min_le_min hm (le_refl _)))

/-- At fixed modulus and tolerance the grid is global but only the tested
positions need be readable. -/
def partiallyShattered (D S b r : ℕ) (w : ℤ) (K : ℝ) : Set ℕ :=
  {m | ∃ d ≤ S, ∃ (E I : Type) (_ : Fintype E) (_ : Fintype I)
    (g : Graph (Fin d) E I) (G : DAG g) (k : E → ℚ) (mask : Fin D → E → Bool),
    (∀ e, Valuation (k e) 0) ∧ ∃ v : Fin m ↪ Fin D, ∀ t : Fin m → Bool,
    ∃ (x : I → ℚ) (f : Fin D → Fin d → ℚ), AtDepth g k x r ∧
      (∀ a, Circuit G (masked k mask a) x (f a)) ∧ (∀ a, Grid b (f a g.root)) ∧
      ∀ i, RealReads (f (v i) g.root) (t i) w K}

theorem full_to_partial : shattered D S b r w K ⊆ partiallyShattered D S b r w K := by
  rintro m ⟨T,⟨d,hd,E,I,fe,fi,g,G,k,mask,hu,rfl⟩,v,hv⟩
  refine ⟨d,hd,E,I,fe,fi,g,G,k,mask,hu,v,fun t => ?_⟩
  obtain ⟨F,⟨x,hx,h⟩,he⟩ := hv t
  choose f hf hg hr using h
  exact ⟨x,f,hx,hf,hg,fun i => by rw [← he i]; exact hr (v i)⟩

theorem partial_bound (hs : 1 ≤ S) (he : w%2 = 0) (hk : 256 ≤ K) :
    ∀ m ∈ partiallyShattered D S b r w K, m ≤ 76*scale D S b r := by
  rintro m ⟨d,hd,E,I,fe,fi,g,G,k,mask,hu,v,hv⟩
  apply partial_cap G k hu mask b r hs hd m v
  intro t
  obtain ⟨x,f,hx,hf,hg,hr⟩ := hv t
  exact ⟨x,f,hx,hf,hg,fun i => ⟨w,K,he,hk,hr i⟩⟩

/-- All three extrema for the same fixed real tolerance. The graphs
attaining the maxima need not coincide. -/
theorem theorem_9_7_all (w : ℤ) (K : ℝ) (hw : 2 ≤ w) (he : w%2 = 0) (hk : 256 ≤ K) :
    ∃ c : ℕ, 0 < c ∧ ∀ D S b r, 4 ≤ S →
      ∃ v p n, IsGreatest (shattered D S b r w K) v ∧
        IsGreatest (partiallyShattered D S b r w K) p ∧ IsGreatest (counts D S b r w K) n ∧
        scale D S b r ≤ c*v ∧ v ≤ p ∧ p ≤ 76*scale D S b r ∧
        2^v ≤ n ∧ n ≤ 2^(76*scale D S b r) := by
  obtain ⟨c,hc,h⟩ := theorem_9_7 w K hw he hk
  refine ⟨c,hc,?_⟩
  intro D S b r hs
  obtain ⟨v,n,hv,hn,hl,_,hm,hu⟩ := h D S b r hs
  have hp := partial_bound (D:=D) (S:=S) (b:=b) (r:=r) (by omega) he hk
  have hvp := full_to_partial hv.1
  obtain ⟨p,hp'⟩ := DigitGraph.greatest _ _ hp ⟨v,hvp⟩
  exact ⟨v,p,n,hv,hp',hn,hl,hp'.2 hvp,hp _ hp'.1,hm,hu⟩

end
end TensorLimits.RealDigits
