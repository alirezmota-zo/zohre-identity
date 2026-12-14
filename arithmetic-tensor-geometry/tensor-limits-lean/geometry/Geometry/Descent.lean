import Geometry.PowerCost
import Geometry.Limit
import Geometry.Border
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace TensorLimits.Lifts
open Finset Filter Topology TensorLimits.Persistence TensorLimits.ComplexBorder

/-!
# Descent through symmetric powers

We take the span of powers of Gaussian rational approximants in a space
indexed by entry multiplicities. This space has polynomial dimension for
a fixed tensor. Linear combinations may have arbitrary complex coefficients,
which can all be absorbed into the third leg before a rational projection.
-/

variable {α β ι : Type} {r j v : ℕ}

/-- Expanding just the first two legs suffices. The third leg is paired
with the product of two basis vectors and then projected to ℚ. -/
theorem scalar_descent {K : Type} [Field K] [CharZero K] [Fintype ι]
    {d : ℕ} (T : Cube α) (u : Fin d → K) (a b : ι → α → Fin d → ℚ)
    (c : ι → α → K)
    (h : ∀ x y z, (T x y z : K) = ∑ i,
      (∑ l, (a i x l : K) * u l) * (∑ l, (b i y l : K) * u l) * c i z) :
    CP T (Fintype.card ι * d^2) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  refine ⟨ι × Fin d × Fin d, inferInstance, by simp [sq],
    fun i x => a i.1 x i.2.1, fun i y => b i.1 y i.2.2,
    fun i z => f (u i.2.1 * u i.2.2 * c i.1 z), ?_⟩
  intro x y z
  have hfix : f (T x y z : K) = (T x y z : ℚ) := by
    have hh := f.map_smul (T x y z : ℚ) (1:K)
    simpa [Rat.smul_def, hf] using hh
  rw [← hfix, h, map_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, sum_mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro l _
  rw [sum_mul, map_sum]
  apply sum_congr rfl
  intro k _
  have hh := f.map_smul (a i x l * b i y k) (u l * u k * c i z)
  simp only [Rat.smul_def, Rat.cast_mul, Rat.cast_id] at hh
  rw [← hh]
  congr 1
  ring

/-- For degree e the usual e³ estimate improves to e². -/
theorem finite_degree_descent {K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Fintype ι] (T : Cube α) (a b c : ι → α → K)
    (h : ∀ x y z, (T x y z : K) = ∑ i, a i x * b i y * c i z) :
    CP T (Fintype.card ι * Module.finrank ℚ K ^ 2) := by
  let B := Module.finBasis ℚ K
  refine scalar_descent T B (fun i x => B.equivFun (a i x))
    (fun i x => B.equivFun (b i x)) c ?_
  intro x y z
  rw [h]
  apply sum_congr rfl
  intro i _
  simp only [← Rat.smul_def, B.sum_equivFun]

abbrev ArrayC (α : Type) := α → α → α → ℂ
abbrev Factors (α δ : Type) (r : ℕ) := Fin r → Fin 3 → α → δ

def toC (T : Cube α) : ArrayC α := fun i j k => T i j k

def productMap (p : Factors α ℂ r) : ArrayC α :=
  fun x y z => ∑ l, p l 0 x * p l 1 y * p l 2 z

def liftG (p : Factors α G r) : Factors α ℂ r :=
  fun l a x => embed (p l a x)

def HasBorder (T : Cube α) (r : ℕ) :=
  toC T ∈ closure (Set.range (productMap (α:=α) (r:=r)))

theorem dense_liftG : DenseRange (liftG (α:=α) (r:=r)) := by
  have h : DenseRange (fun f : α → G => fun i => embed (f i)) :=
    DenseRange.piMap (f:=fun _ => embed) (fun _ => dense_embed)
  have h' : DenseRange (fun f : Fin 3 → α → G => fun j i => embed (f j i)) :=
    DenseRange.piMap (f:=fun _ => fun f : α → G => fun i => embed (f i)) (fun _ => h)
  exact DenseRange.piMap (f:=fun _ => fun f : Fin 3 → α → G =>
    fun j i => embed (f j i)) (fun _ => h')

theorem gaussian_closure {T : Cube α} (h : HasBorder T r) :
    toC T ∈ closure (Set.range (fun p : Factors α G r => productMap (liftG p))) := by
  have hc : Continuous (productMap (α:=α) (r:=r)) := by unfold productMap; fun_prop
  change toC T ∈ closure (Set.range (productMap ∘ (liftG (α:=α) (r:=r))))
  rw [Set.range_comp]
  refine closure_minimal ?_ isClosed_closure h
  rintro _ ⟨p,rfl⟩
  exact image_closure_subset_closure_image hc ⟨p,dense_liftG p,rfl⟩

def powerC (A : ArrayC α) : (v : ℕ) → ArrayC (Axis α v)
  | 0 => fun _ _ _ => 1
  | v+1 => fun x y z => A x.1 y.1 z.1 * powerC A v x.2 y.2 z.2

theorem powerC_cast (A : Cube α) (v : ℕ) :
    powerC (toC A) v = toC (power A v) := by
  induction v with
  | zero => funext x y z; simp [powerC,toC,power]
  | succ v ih => rw [powerC,ih]; funext x y z; simp [toC,power,kron]

abbrev CountVector (α : Type) (v : ℕ) := α × α × α → Fin (v+1)

def entryPolynomial [Fintype α] (v : ℕ) (A : ArrayC α) (e : CountVector α v) : ℂ :=
  ∏ p, A p.1 p.2.1 p.2.2 ^ (e p).val

/-- Each entry of the v-th power is one coordinate of entryPolynomial.
The coordinate depends on the addresses, and works for every A. -/
theorem entry_of_power [Fintype α] (v : ℕ) (x y z : Axis α v) :
    ∃ e : CountVector α v, ∀ A : ArrayC α,
      powerC A v x y z = entryPolynomial v A e := by
  classical
  induction v with
  | zero => exact ⟨fun _ => 0, fun A => by simp [powerC, entryPolynomial]⟩
  | succ v ih =>
    change α × Axis α v at x y z
    obtain ⟨e,he⟩ := ih x.2 y.2 z.2
    let h := (x.1,y.1,z.1)
    let e' : CountVector α (v+1) := fun p =>
      ⟨(if p = h then 1 else 0) + (e p).val, by have := (e p).isLt; split <;> omega⟩
    refine ⟨e',fun A => ?_⟩
    have hpow (p : α × α × α) :
        A p.1 p.2.1 p.2.2 ^ (e' p).val =
        (if p = h then A p.1 p.2.1 p.2.2 else 1) * A p.1 p.2.1 p.2.2 ^ (e p).val := by
      simp only [e', pow_add]
      split <;> simp
    simp only [powerC, he, entryPolynomial, hpow, prod_mul_distrib, prod_ite_eq', mem_univ,
      ↓reduceIte,h]

theorem small_span {δ κ : Type} [Fintype δ] (a : κ → δ → ℂ) {y : δ → ℂ}
    (h : y ∈ closure (Set.range a)) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ Fintype.card δ ∧
      ∃ (p : ι → κ) (c : ι → ℂ), ∀ i, y i = ∑ t, c t * a (p t) i := by
  classical
  let V := Submodule.span ℂ (Set.range a)
  have hy : y ∈ V := closure_minimal Submodule.subset_span V.closed_of_finiteDimensional h
  obtain ⟨B,hB,hspan,hli⟩ := exists_linearIndependent ℂ (Set.range a)
  letI : Finite B := hli.finite
  letI : Fintype B := Fintype.ofFinite _
  have hb : Fintype.card B ≤ Fintype.card δ := by
    simpa only [Module.finrank_pi] using hli.fintype_card_le_finrank
  have hv : y ∈ Submodule.span ℂ (Set.range (Subtype.val : B → δ → ℂ)) := by
    rw [Subtype.range_coe,hspan]
    exact hy
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  have hex : ∀ b : B, ∃ p : κ, a p = b.val := fun b => hB b.property
  choose p hp using hex
  refine ⟨B,inferInstance,hb,p,c,fun i => ?_⟩
  rw [← hc, sum_apply]
  simp only [hp, Pi.smul_apply, smul_eq_mul]

/-- Complex border rank r gives a power identity with only polynomially
many Gaussian rational rank-r bases. -/
theorem symmetric_span [Fintype α] {T : Cube α} (h : HasBorder T r) (v : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ (v+1)^(Fintype.card α ^ 3) ∧
      ∃ (p : ι → Factors α G r) (c : ι → ℂ), ∀ x y z,
        (power T v x y z : ℂ) = ∑ t, c t * powerC (productMap (liftG (p t))) v x y z := by
  classical
  have hc : Continuous (entryPolynomial (α:=α) v) := by unfold entryPolynomial; fun_prop
  have hcl := image_closure_subset_closure_image hc
    ⟨toC T,gaussian_closure h,rfl⟩
  rw [← Set.range_comp] at hcl
  obtain ⟨ι,fi,hcard,p,c,he⟩ := small_span _ hcl
  refine ⟨ι,fi,?_,p,c,fun x y z => ?_⟩
  · simpa only [CountVector,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
      pow_succ,pow_zero,one_mul,mul_assoc] using hcard
  · obtain ⟨e,he'⟩ := entry_of_power v x y z
    change toC (power T v) x y z = _
    rw [← powerC_cast]
    simp only [he',he e,Function.comp_apply]

/-- The same term index set works for every member of the spanning family. -/
theorem gaussian_power (α : Type) (r v : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = r^v ∧
    ∀ p : Factors α G r, ∃ a b c : ι → Axis α v → G, ∀ x y z,
      powerC (productMap (liftG p)) v x y z =
      ∑ t, embed (a t x) * embed (b t y) * embed (c t z) := by
  induction v with
  | zero =>
    refine ⟨Unit,inferInstance,by simp,fun _ =>
      ⟨fun _ _ => (1,0),fun _ _ => (1,0),fun _ _ => (1,0),?_⟩⟩
    intro x y z
    have h : embed (1,0) = 1 := by apply Complex.ext <;> simp [embed]
    simp [h,powerC]
  | succ v ih =>
    obtain ⟨ι,fi,hi,hp⟩ := ih
    refine ⟨Fin r × ι,inferInstance,by simp [hi,pow_succ'],?_⟩
    intro p
    obtain ⟨a,b,c,he⟩ := hp p
    refine ⟨fun i x => mul (p i.1 0 x.1) (a i.2 x.2),
      fun i y => mul (p i.1 1 y.1) (b i.2 y.2),
      fun i z => mul (p i.1 2 z.1) (c i.2 z.2),?_⟩
    intro x y z
    change α × Axis α v at x y z
    simp only [powerC,he,Fintype.sum_prod_type,embed_mul]
    unfold productMap liftG
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring

def gi (k : Fin 2) : ℂ := if k = 0 then 1 else Complex.I
def gc (u : G) (k : Fin 2) : ℚ := if k = 0 then u.1 else u.2

theorem sum_gc (u : G) : ∑ i : Fin 2, (gc u i : ℂ) * gi i = embed u := by
  rw [Fin.sum_univ_two]
  apply Complex.ext <;> simp [gc,gi,embed]

/-- Every integer tensor in the Euclidean closure of r complex products
has a rational decomposition of its v-th power with polynomial overhead.
This proves the descent estimate without an algebraic closure assumption. -/
theorem border_descent [Fintype α] {T : Cube α} (h : HasBorder T r) (v : ℕ) :
    ∃ s ≤ 4*(v+1)^(Fintype.card α ^ 3)*r^v, CP (power T v) s := by
  classical
  obtain ⟨ι,fi,hcard,p,u,he⟩ := symmetric_span h v
  obtain ⟨κ,fk,hk,hp⟩ := gaussian_power α r v
  choose a b c ha using hp
  refine ⟨Fintype.card (ι × κ) * 2^2,?_,?_⟩
  · rw [Fintype.card_prod,hk,show 2^2 = 4 by decide,mul_comm _ 4,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)
  · refine scalar_descent (power T v) gi
      (fun i : ι × κ => fun x => gc (a (p i.1) i.2 x))
      (fun i y => gc (b (p i.1) i.2 y))
      (fun i z => u i.1 * embed (c (p i.1) i.2 z)) ?_
    intro x y z
    rw [he,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [ha, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [sum_gc,sum_gc]
    ring

theorem CP.hasBorder {T : Cube α} (h : CP T r) : HasBorder T r := by
  classical
  obtain ⟨ι,fi,hi,a,b,c,hp⟩ := h
  let e := Fintype.equivFinOfCardEq hi
  let p : Factors α ℂ r := fun l s x =>
    if s = 0 then ↑(a (e.symm l) x) else if s = 1 then ↑(b (e.symm l) x) else ↑(c (e.symm l) x)
  apply subset_closure
  refine ⟨p,?_⟩
  funext x y z
  have he := congrArg (fun q : ℚ => (q:ℂ)) (hp x y z)
  simp only [Rat.cast_intCast,Rat.cast_sum,Rat.cast_mul] at he
  unfold toC productMap
  rw [he]
  exact Fintype.sum_equiv e.symm _ _ (fun i => by simp [p])

/-- Congruence is preserved on taking any number of tensor powers. -/
theorem Cong.tensorPowers {w : ℤ} {T A : Cube α} (h : Cong w T A) (v : ℕ) :
    Cong w (power T v) (power A v) := by
  induction v with
  | zero => intro x y z; simp [power]
  | succ v ih =>
    intro x y z
    change α × Axis α v at x y z
    have h₁ := dvd_mul_of_dvd_left (h x.1 y.1 z.1) (power T v x.2 y.2 z.2)
    have h₂ := dvd_mul_of_dvd_right (ih x.2 y.2 z.2) (A x.1 y.1 z.1)
    convert dvd_add h₁ h₂ using 1
    simp only [power,kron]
    ring

def CanBorder (S : Cube α) (w : ℤ) (j r : ℕ) :=
  ∃ A, Cong w (power S j) A ∧ HasBorder A r

theorem CanBorder.strict {S : Cube α} {w : ℤ} {x : ℝ} (hj : 0 < j)
    (h : CanBorder S w j r) (hx : (r : ℝ) < x^j) [Fintype α] :
    Below S w x := by
  obtain ⟨A,ha,hr⟩ := h
  letI := Classical.choice (axis_fintype (α := α) j)
  obtain ⟨v,hv,ht⟩ := poly_descent_rate r (Fintype.card (Axis α j)^3) hx
  obtain ⟨s,hs,hcp⟩ := border_descent hr v
  refine ⟨j*v,s,Nat.mul_pos hj hv,?_,?_⟩
  · refine ⟨_,?_, hcp.pullback (group α j v)⟩
    rw [power_mul]
    exact fun x y z => ha.tensorPowers v _ _ _
  · rw [pow_mul]
    exact lt_of_le_of_lt (by exact_mod_cast hs) ht

variable [Fintype α]

theorem border_exists (S : Cube α) (w : ℤ) (m : ℕ) : ∃ r, CanBorder S w m r := by
  obtain ⟨A,hA,hr⟩ := rank_can S w m
  exact ⟨_,A,hA,hr.hasBorder⟩

open Classical in
def borderRank (S : Cube α) (w : ℤ) (m : ℕ) := Nat.find (border_exists S w m)

theorem border_can (S : Cube α) (w : ℤ) (m : ℕ) : CanBorder S w m (borderRank S w m) := by
  classical
  exact Nat.find_spec (border_exists S w m)

theorem CanBorder.bound {S : Cube α} {w : ℤ} (h : CanBorder S w j r) :
    borderRank S w j ≤ r := by
  classical
  exact Nat.find_min' (border_exists S w j) h

theorem border_le_lift (S : Cube α) (w : ℤ) (m : ℕ) :
    borderRank S w m ≤ liftRank S w m := by
  obtain ⟨A,hA,hr⟩ := rank_can S w m
  exact CanBorder.bound ⟨A,hA,hr.hasBorder⟩

def borderRoot (S : Cube α) (w : ℤ) (m : ℕ) :=
  (borderRank S w m : ℝ) ^ (m:ℝ)⁻¹

theorem borderRoot_le_root (S : Cube α) (w : ℤ) (m : ℕ) :
    borderRoot S w m ≤ root S w m :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast border_le_lift S w m) (by positivity)

theorem rate_le_borderRoot (S : Cube α) (w : ℤ) (hj : 0 < j) :
    rate S w ≤ borderRoot S w j := by
  by_contra! h
  have hn : 0 ≤ borderRoot S w j := Real.rpow_nonneg (by positivity) _
  have hh := pow_lt_pow_left₀ h hn hj.ne'
  rw [borderRoot, Real.rpow_inv_natCast_pow (by positivity) hj.ne'] at hh
  exact (lt_irrefl _) ((rate_lt_iff (hn.trans_lt h)).mpr ((border_can S w j).strict hj hh))

/-- Proposition 3.1, equality of the two limits for every integer modulus,
including all integer targets, without nonvanishing assumptions. -/
theorem tendsto_borderRoot (S : Cube α) (w : ℤ) :
    Tendsto (borderRoot S w) atTop (𝓝 (rate S w)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_root S w) ?_ ?_
  · exact (eventually_gt_atTop 0).mono (fun _ hm => rate_le_borderRoot S w hm)
  · exact Eventually.of_forall (borderRoot_le_root S w)

theorem borderRoot_pow (S : Cube α) (w : ℤ) {q : ℕ} (hq : 0 < q) :
    Tendsto (borderRoot S (w^q)) atTop (𝓝 (rate S w)) := by
  simpa only [rate_pow S w hq] using tendsto_borderRoot S (w^q)

omit [Fintype α] in
/-- Holding the number field fixed while taking arbitrarily many copies
requires the projection cost only once. -/
theorem finite_degree_power {K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] [Fintype ι] (T : Cube α) (a b c : ι → α → K)
    (h : ∀ x y z, (T x y z : K) = ∑ i, a i x * b i y * c i z) (v : ℕ) :
    CP (power T v) (Fintype.card ι ^ v * Module.finrank ℚ K ^ 2) := by
  have aux : ∃ (κ : Type) (_ : Fintype κ), Fintype.card κ = Fintype.card ι ^ v ∧
      ∃ x y z : κ → Axis α v → K, ∀ i j k,
        (power T v i j k : K) = ∑ t, x t i * y t j * z t k := by
    induction v with
    | zero => exact ⟨Unit,inferInstance,by simp,1,1,1,by simp [power]⟩
    | succ v ih =>
      obtain ⟨κ,fi,hcard,x,y,z,hxyz⟩ := ih
      refine ⟨ι × κ,inferInstance,by simp [hcard,pow_succ'],
        fun t i => a t.1 i.1 * x t.2 i.2,
        fun t j => b t.1 j.1 * y t.2 j.2,
        fun t k => c t.1 k.1 * z t.2 k.2, ?_⟩
      intro i j k
      change α × Axis α v at i j k
      simp only [power,kron,Int.cast_mul,h,hxyz,Fintype.sum_prod_type,sum_mul_sum]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro u _
      ring
  obtain ⟨κ,fi,hcard,x,y,z,hxyz⟩ := aux
  rw [← hcard]
  exact finite_degree_descent _ x y z hxyz

theorem rate_pow_le_borderRank (S : Cube α) (w : ℤ) (hj : 0 < j) :
    (rate S w)^j ≤ (borderRank S w j : ℝ) := by
  have hh := pow_le_pow_left₀ (rate_nonneg S w) (rate_le_borderRoot S w hj) j
  rwa [borderRoot, Real.rpow_inv_natCast_pow (by positivity) hj.ne'] at hh

end TensorLimits.Lifts
