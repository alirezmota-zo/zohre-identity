import Zohre.Factorisation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Truncation estimates. All sums and products have their ordinary
unconditional meanings. The finite sets include every zero up to T. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Zohre

def pf (p : Nat.Primes) := primeFactor p ^ 2
def hf (i : Upper) := height (rho i).im
def xf (i : Upper) := ‖shift (rotate (rho i)) 8‖

lemma p_bounds (p : Nat.Primes) : 0 < primeFactor p ∧ primeFactor p ≤ 1 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  unfold primeFactor
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith)),
    sub_le_self _ (by positivity)⟩

lemma pf_bounds (p : Nat.Primes) : 0 ≤ pf p ∧ pf p ≤ 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (p_bounds p).1.le (p_bounds p).2⟩

lemma hf_bounds (i : Upper) : 0 ≤ hf i ∧ hf i ≤ 1 :=
  ⟨(height_bounds _).1.le,(height_bounds _).2⟩

lemma xf_lower (i : Upper) : 1 + 2 / (1 + (rho i).im^2) < xf i :=
  localLower _ (inStrip zeros i)

theorem xf_one (i : Upper) : 1 ≤ xf i :=
  le_trans (le_add_of_nonneg_right (by positivity)) (xf_lower i).le

theorem log_moment (t : Finset Upper) :
    ∑ i ∈ t, (2 : ℝ) / ((rho i).im^2 + 3) ≤ log (π/3) := by
  have h : HasProd xf (π/3) := analytic_products.atTwo
  have hp : (∏ i ∈ t, xf i) ≤ π/3 := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop t] with u hu
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hu
      (fun i _ => zero_le_one.trans (xf_one i)) (fun i _ _ => xf_one i)
  have hpos (i : Upper) : 0 < xf i := zero_lt_one.trans_le (xf_one i)
  have hl := Real.log_le_log (Finset.prod_pos fun i _ => hpos i) hp
  rw [Real.log_prod (fun i _ => (hpos i).ne')] at hl
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hl
  let x := 1 + 2 / (1 + (rho i).im^2)
  have hx : 0 < x := by unfold x; positivity
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at hlog
  have hid : 2 / ((rho i).im^2 + 3) = 1 - x⁻¹ := by
    unfold x
    field_simp
    ring
  rw [hid]
  exact le_trans (by linarith : 1 - x⁻¹ ≤ log x) (Real.log_le_log hx (xf_lower i).le)

lemma height_tail (T : ℝ) (ht : 0 < T) (s : Finset Upper)
    (hs : ∀ i ∈ s, T < (rho i).im) :
    ∑ i ∈ s, (1 - hf i) ≤ 18 / T^2 * log (π/3) := by
  have hb := mul_le_mul_of_nonneg_left (log_moment s) (by positivity : 0 ≤ 18 / T^2)
  rw [Finset.mul_sum] at hb
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) hb
  have hx := hs i hi
  have hu : T^2 ≤ (rho i).im^2 := by gcongr
  have hk := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (rho i).im^2 + 3)
  unfold hf height
  rw [sub_sub_cancel]
  field_simp
  nlinarith [sq_nonneg (rho i).im]

lemma prime_tail (N : ℕ) (hn : 0 < N) (s : Finset Nat.Primes)
    (hs : ∀ p ∈ s, N ≤ p.val) :
    ∑ p ∈ s, (1 - pf p) ≤ 2 / (N:ℝ) := by
  let f : ℕ → ℝ := fun k => 2 / (k:ℝ)
  let m := s.sup (fun p => p.val) + N + 1
  have hsub : s.image (fun p => p.val) ⊆ Finset.Ico N m := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    have hb : p.val ≤ s.sup (fun p => p.val) := Finset.le_sup hp
    exact Finset.mem_Ico.mpr ⟨hs p hp,by unfold m; omega⟩
  have hmon := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => f k - f (k+1)) hsub
    (by
      intro k hk _
      have hk' : 0 < k := hn.trans_le (Finset.mem_Ico.mp hk).1
      apply sub_nonneg.mpr
      unfold f
      gcongr
      omega)
  rw [Finset.sum_image (g := fun p : Nat.Primes => p.val) (f := fun k => f k - f (k+1)) (by exact Nat.Primes.coe_nat_injective.injOn),
    Finset.sum_Ico_eq_sub _ (show N ≤ m by unfold m; omega),
    Finset.sum_range_sub' f, Finset.sum_range_sub' f] at hmon
  have h0 : 0 ≤ f m := by unfold f; positivity
  have hu : f 0 - f m - (f 0 - f N) ≤ 2 / (N:ℝ) := by
    change _ ≤ f N
    linarith
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hmon.trans hu)
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.property.pos
  calc
    1 - pf p ≤ 2 * (1 - primeFactor p) := by unfold pf; nlinarith [sq_nonneg (1 - primeFactor p)]
    _ = 2 / ((p : ℝ)^2 + (p : ℝ) + 1) := by rw [primeFactor, sub_sub_cancel]; ring
    _ ≤ 2 / ((p : ℝ)^2 + (p : ℝ)) := by exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ = f p.val - f (p.val + 1) := by
        unfold f
        rw [Nat.cast_add, Nat.cast_one]
        field_simp
        ring

theorem absolute_convergence :
    (Summable (fun p => ‖pf p - 1‖)) ∧ (Summable (fun i => ‖hf i - 1‖)) := by
  constructor
  · apply summable_of_sum_le (c := 2 / ((1 : ℕ):ℝ)) (fun _ => norm_nonneg _)
    intro s
    simpa only [Real.norm_eq_abs, abs_sub_comm _ (1:ℝ),
      abs_of_nonneg (sub_nonneg.mpr (pf_bounds _).2)]
      using prime_tail 1 (by decide) s (fun p _ => p.property.pos)
  · apply summable_of_sum_le (c := 18 / (1:ℝ)^2 * log (π/3)) (fun _ => norm_nonneg _)
    intro s
    have hh (i : Upper) : 1 < (rho i).im := by
      have hu : 41 < (rho i).im^2 := largeHeight (inStrip zeros) analytic_products.atTwo i
      nlinarith [zeros.upper i]
    have hw (i : Upper) : ‖hf i - 1‖ = 1 - hf i := by
      rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hf_bounds i).2)]
    simp only [hw]
    exact height_tail 1 (by norm_num) s (fun i _ => hh i)

theorem hf_prod : HasProd hf (∏' i, hf i) :=
  (boundedProduct (fun i => (hf_bounds i).1) (fun i => (hf_bounds i).2)).hasProd

theorem pf_prod : HasProd pf (P^2) := by
  rw [P,primeProduct.tprod_eq]
  exact primeProduct.pow 2

lemma prod_loss {ι : Type*} (f : ι → ℝ) (hb : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (s : Finset ι) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ht := Finset.prod_le_one₀ (s := s) (fun i _ => (hb i).1) (fun i _ => (hb i).2)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hb a).2) (sub_nonneg.mpr ht)]

lemma remainder {ι : Type*} (f : ι → ℝ) (hb : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (s : Finset ι) {a b : ℝ} (h : HasProd f a)
    (hs : ∀ t : Finset ι, Disjoint t s → ∑ i ∈ t, (1 - f i) ≤ b) :
    a ≤ ∏ i ∈ s, f i ∧ (∏ i ∈ s, f i) - a ≤ b := by
  classical
  constructor
  · apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop s] with u hu
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hu (fun i _ => (hb i).1)
      (fun i _ _ => (hb i).2)
  · apply le_of_tendsto (tendsto_const_nhds.sub h)
    filter_upwards [eventually_ge_atTop s] with u hu
    have h1 := Finset.prod_le_one₀ (s := s) (fun i _ => (hb i).1) (fun i _ => (hb i).2)
    have h2 := Finset.prod_le_one₀ (s := u \ s) (fun i _ => (hb i).1) (fun i _ => (hb i).2)
    have h3 := (prod_loss f hb (u \ s)).trans (hs _ Finset.sdiff_disjoint)
    change (∏ i ∈ s, f i) - (∏ i ∈ u, f i) ≤ b
    rw [← Finset.prod_sdiff hu]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem positive : 0 < zohreProduct rho := by
  rw [product_eq]
  change 0 < P^2 * ∏' i, hf i
  have hp : 0 < P := by
    have := A_pos
    rw [P, primeProduct.tprod_eq]
    positivity
  have hw : ∏' i, hf i ≠ 0 := by
    have hpos (i : Upper) : 1 + (hf i - 1) ≠ 0 := by
      rw [add_sub_cancel]
      exact (height_bounds _).1.ne'
    simpa only [add_sub_cancel] using
      tprod_one_add_ne_zero_of_summable hpos absolute_convergence.2
  exact mul_pos (by positivity) (lt_of_le_of_ne
    (HasProd.nonneg (fun i => (hf_bounds i).1) hf_prod) (Ne.symm hw))

lemma finitePrimes (N : ℕ) : {p : Nat.Primes | p.val ≤ N}.Finite :=
  (Set.finite_Iic N).preimage Nat.Primes.coe_nat_injective.injOn

lemma finiteHeights (T : ℝ) : {i : Upper | (rho i).im ≤ T}.Finite := by
  have h : {p : Zero | ‖point p‖ ≤ 1+T}.Finite :=
    Complex.Hadamard.divisorZeroIndex₀_norm_le_finite _ (Set.subset_univ _)
  apply (h.preimage (f := fun i : Upper => i.val) Subtype.val_injective.injOn).subset
  intro i hi
  change (rho i).im ≤ T at hi
  change ‖rho i‖ ≤ 1+T
  have hi' := zeros.upper i
  have hx := zeros.strip i
  have he : ‖rho i‖^2 = (rho i).re^2 + (rho i).im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0 ≤ T + (rho i).im)]

def primesTo (N : ℕ) := (finitePrimes N).toFinset
def heightsTo (T : ℝ) := (finiteHeights T).toFinset

def truncated (N : ℕ) (T : ℝ) :=
  (∏ p ∈ primesTo N, pf p) * (∏ i ∈ heightsTo T, hf i)

/-- The one-sided error estimate on page 6. No RH input. -/
theorem truncation (N : ℕ) (T : ℝ) (hn : 0 < N) (ht : 0 < T) :
    0 ≤ truncated N T - zohreProduct rho ∧
    truncated N T - zohreProduct rho ≤ 2/(N:ℝ) + 18/T^2 * log (π/3) := by
  classical
  have hp := remainder pf pf_bounds (primesTo N) (b := 2/(N:ℝ)) pf_prod (by
    intro s hs
    apply prime_tail N hn
    intro p hp
    have hn' := Finset.disjoint_left.mp hs hp
    simp only [primesTo,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hn'
    exact le_of_not_ge hn')
  have hz := remainder hf hf_bounds (heightsTo T) (b := 18/T^2 * log (π/3)) hf_prod (by
    intro s hs
    apply height_tail T ht
    intro i hi
    have hi' := Finset.disjoint_left.mp hs hi
    simp only [heightsTo,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hi'
    exact lt_of_not_ge hi')
  have hm : 0 ≤ ∏' i, hf i := HasProd.nonneg (fun i => (hf_bounds i).1) hf_prod
  have hq := Finset.prod_le_one₀ (s := primesTo N) (fun p _ => (pf_bounds p).1)
    (fun p _ => (pf_bounds p).2)
  have hu := Finset.prod_le_one₀ (s := heightsTo T) (fun i _ => (hf_bounds i).1)
    (fun i _ => (hf_bounds i).2)
  rw [product_eq]
  change 0 ≤ truncated N T - P^2 * (∏' i, hf i) ∧
    truncated N T - P^2 * (∏' i, hf i) ≤ _
  unfold truncated
  refine ⟨sub_nonneg.mpr (mul_le_mul hp.1 hz.1 hm ((sq_nonneg P).trans hp.1)), ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hu),
    mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr (hp.1.trans hq)), hp.2, hz.2]

end Zohre
