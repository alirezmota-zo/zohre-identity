import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology Real
noncomputable section
namespace Zohre

/-!
The Euler product and the comparison of infinite products are proved below.
The generic criterion takes a zero family and three paired products.
Zohre.Factorisation proves these inputs for the zeta divisor.
-/

variable {ι : Type*}

/-- Division of two real products with nonzero denominator limit. -/
lemma quotient {f g : ι → ℝ} {a b : ℝ}
    (hf : HasProd f a) (hg : HasProd g b) (hb : b ≠ 0) :
    HasProd (fun i => f i / g i) (a / b) := by
  unfold HasProd at *
  simpa only [Finset.prod_div_distrib, Pi.div_def] using hf.div hg hb

/-- A real family of factors in [0,1] has a product (possibly zero). -/
lemma boundedProduct {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    Multipliable f := by
  classical
  let F := fun s : Finset ι => ∏ i ∈ s, f i
  have hf : Antitone F := by
    intro s t h
    unfold F
    rw [← Finset.prod_sdiff h (f := f)]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => h0 i)
      (Finset.prod_le_one₀ (fun i _ => h0 i) (fun i _ => h1 i))
  have hb : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg fun i _ => h0 i
  exact ⟨_, tendsto_atTop_ciInf hf hb⟩

/-- One strict factor survives the limit if the larger product is positive. -/
theorem compareProducts {f g : ι → ℝ} {a b : ℝ}
    (hf : HasProd f a) (hg : HasProd g b) (hb : 0 < b)
    (hpos : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ g i) :
    a ≤ b ∧ (a = b ↔ ∀ i, f i = g i) := by
  classical
  have c (s : Finset ι) : (∏ j ∈ s, f j) ≤ ∏ j ∈ s, g j :=
    Finset.prod_le_prod₀ (fun j _ => hpos j) (fun j _ => hle j)
  refine ⟨le_of_tendsto_of_tendsto' hf hg c, ?_⟩
  constructor
  · intro he i
    have h : a * g i ≤ b * f i := by
      unfold HasProd at hf hg
      apply le_of_tendsto_of_tendsto (hf.mul_const (g i)) (hg.mul_const (f i))
      change ∀ᶠ s : Finset ι in atTop, (∏ j ∈ s, f j) * g i ≤ (∏ j ∈ s, g j) * f i
      filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
      have hi : i ∈ s := hs (Finset.mem_singleton_self i)
      rw [← s.prod_erase_mul f hi, ← s.prod_erase_mul g hi, mul_assoc, mul_assoc,
          mul_comm (g i) (f i)]
      exact mul_le_mul_of_nonneg_right (c _) (mul_nonneg (hpos i) ((hpos i).trans (hle i)))
    rw [he] at h
    exact le_antisymm (hle i) (le_of_mul_le_mul_left h hb)
  · intro h
    exact hf.unique (hg.congr_fun h)

def primeFactor (p : Nat.Primes) : ℝ :=
  1 - 1 / ((p : ℝ)^2 + (p : ℝ) + 1)

def P : ℝ := ∏' p : Nat.Primes, primeFactor p
def A : ℝ := ‖riemannZeta 3‖

lemma A_pos : 0 < A :=
  norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

lemma primeAlgebra (x : ℝ) (hx : 1 < x) :
    1 - 1 / (x^2 + x + 1) = (1 - (x^3)⁻¹)⁻¹ / (1 - (x^2)⁻¹)⁻¹ := by
  have hx' : 0 < x := by linarith
  have h3 : x^3 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hx (by decide)))
  have h2 : x^2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hx (by decide)))
  field_simp
  ring

/-- Evaluation of the prime product from Mathlib's Euler product. -/
theorem primeProduct : HasProd primeFactor (A / (π^2 / 6)) := by
  have h3 := (riemannZeta_eulerProduct_hasProd (s := 3) (by norm_num)).norm
  have h2 := (riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)).norm
  rw [riemannZeta_two, norm_div, norm_pow, Complex.norm_of_nonneg pi_pos.le,
      Complex.norm_ofNat] at h2
  apply (quotient h3 h2 (by positivity)).congr_fun
  intro p
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.property.one_lt
  have h (k : ℕ) (hk : 0 < k) :
      ‖(1 - ((p : ℂ)^k)⁻¹)⁻¹‖ = (1 - ((p : ℝ)^k)⁻¹)⁻¹ := by
    have hg : 1 < (p : ℝ)^k := one_lt_pow₀ hp (by omega)
    have hn : 0 ≤ (1 - ((p : ℝ)^k)⁻¹)⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hg.le))
    simpa only [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_natCast] using Complex.norm_of_nonneg hn
  unfold primeFactor
  rw [primeAlgebra _ hp]
  simp only [Complex.cpow_neg, Complex.cpow_ofNat, h 3 (by decide), h 2 (by decide)]

/-- Parameter in the rotated zero plane. -/
def rotate (ρ : ℂ) : ℂ := ⟨ρ.im, 1/2 - ρ.re⟩

def base (z : ℂ) := 4*z^2 + 1

def shift (z : ℂ) (k : ℂ) := (base z + k) / base z

def height (x : ℝ) : ℝ := 1 - 576 / (4*x^2+25)^2

def full (z : ℂ) : ℂ := 1 - 576 / (4*z^2+25)^2

lemma height_bounds (x : ℝ) : 0 < height x ∧ height x ≤ 1 := by
  unfold height
  constructor
  · apply sub_pos.mpr
    rw [div_lt_one (by positivity)]
    nlinarith [sq_nonneg (4*x^2)]
  · exact sub_le_self _ (by positivity)

lemma displacement (z : ℂ) :
    ‖4*z^2+25‖^2 - (4*z.re^2+25)^2 =
    8*z.im^2*(4*z.re^2-25) + 16*z.im^4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num [pow_two, Complex.mul_re, Complex.mul_im]
  ring

lemma onLine (z : ℂ) (hz : z.im = 0) : height z.re = ‖full z‖ := by
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz]
  have hf : (height z.re : ℂ) = full z := by
    unfold height full
    push_cast
    rw [he]
  rw [← hf, Complex.norm_of_nonneg (height_bounds _).1.le]

lemma offLine (z : ℂ) (h : 25 < 4*z.re^2) (hz : z.im ≠ 0) :
    height z.re < ‖full z‖ := by
  have h1 : (4*z.re^2+25)^2 < ‖4*z^2+25‖^2 := by
    apply sub_pos.mp
    rw [displacement]
    have : 0 < 4*z.re^2-25 := sub_pos.mpr h
    positivity
  unfold height full
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  rw [norm_one, norm_div, norm_pow, Complex.norm_ofNat]
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) (by positivity) h1) _

/-- The paired xi factors at s=2,3,4 have increments 8,24,48. -/
lemma base_ne (z : ℂ) (hs : 4*z.im^2 < 1) : base z ≠ 0 := by
  have h : 0 < (base z).re := by
    norm_num [base, pow_two, Complex.mul_re]
    nlinarith [sq_nonneg z.re]
  intro e
  rw [e, Complex.zero_re] at h
  exact lt_irrefl _ h

lemma factorisation (z : ℂ) (hs : 4*z.im^2 < 1) :
    full z = shift z 48 / (shift z 24 * shift z 24) := by
  have hd := base_ne z hs
  have hu : base z + 24 ≠ 0 := by
    have h : 0 < (base z + 24).re := by
      norm_num [base, pow_two, Complex.mul_re]
      nlinarith [sq_nonneg z.re]
    intro e
    rw [e, Complex.zero_re] at h
    exact lt_irrefl _ h
  have e : 4*z^2 + 25 = base z + 24 := by unfold base; ring
  unfold full shift
  rw [e]
  field_simp
  ring

/-- A pointwise estimate from the s=2 factor, valid throughout the strip. -/
lemma localLower (z : ℂ) (hs : 4*z.im^2 < 1) :
    1 + 2 / (1 + z.re^2) < ‖shift z 8‖ := by
  have hd := base_ne z hs
  have e : shift z 8 = 1 + 8 / base z := by
    unfold shift
    field_simp
  rw [e]
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, Complex.div_re]
  norm_num
  have p : 0 < (1 - 4*z.im^2) * (12*z.re^2 + 3 + 4*z.im^2) :=
    mul_pos (sub_pos.mpr hs) (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (Complex.normSq_pos.mpr hd)]
  rw [Complex.normSq_apply]
  norm_num [base, pow_two, Complex.mul_re, Complex.mul_im]
  linarith only [p]

lemma oneFactor {g : ι → ℝ} {b : ℝ} (hg : HasProd g b)
    (h : ∀ i, 1 ≤ g i) (i : ι) : g i ≤ b := by
  classical
  apply ge_of_tendsto hg
  change ∀ᶠ s : Finset ι in atTop, g i ≤ ∏ j ∈ s, g j
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
  have hi : i ∈ s := hs (Finset.mem_singleton_self i)
  have h1 : 1 ≤ ∏ j ∈ s.erase i, g j := by
    simpa using (Finset.prod_le_prod₀ (s := s.erase i) (f := fun _ => (1 : ℝ))
      (g := g) (fun _ _ => zero_le_one) (fun j _ => h j))
  rw [← s.prod_erase_mul g hi]
  exact le_mul_of_one_le_left (zero_le_one.trans (h i)) h1

lemma largeHeight {z : ι → ℂ} (hs : ∀ i, 4*(z i).im^2 < 1)
    (h2 : HasProd (fun i => ‖shift (z i) 8‖) (π/3)) (i : ι) :
    41 < (z i).re^2 := by
  have h1 : ∀ j, 1 ≤ ‖shift (z j) 8‖ := by
    intro j
    exact le_trans (le_add_of_nonneg_right (by positivity)) (localLower _ (hs j)).le
  have h := (localLower (z i) (hs i)).trans_le (oneFactor h2 h1 i)
  have t : 2 / (1 + (z i).re^2) < 1 / 21 := by linarith [Real.pi_lt_d4]
  rw [div_lt_iff₀ (by positivity)] at t
  linarith

/-- The explicit hypotheses are the three absolute values of the
paired Hadamard formula at 2, 3 and 4. A is the norm of zeta(3). -/
structure XiProducts (z : ι → ℂ) : Prop where
  atTwo : HasProd (fun i => ‖shift (z i) 8‖) (π / 3)
  atThree : HasProd (fun i => ‖shift (z i) 24‖) (3*A / π)
  atFour : HasProd (fun i => ‖shift (z i) 48‖) (2*π^2 / 15)

def W : ℝ := (2*π^2 / 15) / ((3*A / π) * (3*A / π))

lemma W_pos : 0 < W := by
  have := A_pos
  unfold W
  positivity

lemma fullProduct {z : ι → ℂ} (hs : ∀ i, 4*(z i).im^2 < 1)
    (hx : XiProducts z) : HasProd (fun i => ‖full (z i)‖) W := by
  have := A_pos
  apply (quotient hx.atFour (hx.atThree.mul hx.atThree) (by positivity)).congr_fun
  intro i
  rw [factorisation _ (hs i), norm_div, norm_mul]

theorem cancellation : P^2 * W = 8 / 15 := by
  have hA := A_pos
  unfold P W
  rw [primeProduct.tprod_eq]
  field_simp
  ring

def M (z : ι → ℂ) : ℝ := P^2 * ∏' i, height (z i).re

theorem comparison {z : ι → ℂ} (hs : ∀ i, 4*(z i).im^2 < 1) (hx : XiProducts z) :
    M z ≤ 8 / 15 ∧ (M z = 8 / 15 ↔ ∀ i, (z i).im = 0) := by
  have hle (i : ι) : height (z i).re ≤ ‖full (z i)‖ := by
    by_cases h : (z i).im = 0
    · exact (onLine _ h).le
    · exact (offLine _ (by linarith [largeHeight hs hx.atTwo i]) h).le
  have prod : Multipliable (fun i => height (z i).re) :=
    boundedProduct (fun _ => (height_bounds _).1.le) (fun _ => (height_bounds _).2)
  have cmp := compareProducts prod.hasProd (fullProduct hs hx) W_pos
    (fun _ => (height_bounds _).1.le) hle
  have hp : 0 < P^2 := by
    have := A_pos
    unfold P
    rw [primeProduct.tprod_eq]
    positivity
  unfold M
  rw [← cancellation]
  refine ⟨mul_le_mul_of_nonneg_left cmp.1 hp.le, ?_⟩
  rw [mul_right_inj' hp.ne', cmp.2]
  constructor
  · intro he i
    by_contra hi
    exact (offLine _ (by linarith [largeHeight hs hx.atTwo i]) hi).ne (he i)
  · exact fun he i => onLine _ (he i)

/-- The enumeration supplies the upper zeros. Coverage allows the lower
partner 1 - ρ. Repeated indices are allowed, as multiplicities are counted.
The three product hypotheses are on this very same indexed family. -/
structure ZeroList (ρ : ι → ℂ) : Prop where
  root : ∀ i, riemannZeta (ρ i) = 0
  upper : ∀ i, 0 < (ρ i).im
  strip : ∀ i, 0 < (ρ i).re ∧ (ρ i).re < 1
  covers : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) →
    s ≠ 1 → ∃ i, s = ρ i ∨ s = 1 - ρ i

lemma inStrip {ρ : ι → ℂ} (h : ZeroList ρ) (i : ι) :
    4*(rotate (ρ i)).im^2 < 1 := by
  change 4*(1/2 - (ρ i).re)^2 < 1
  exact (by nlinarith [mul_pos (h.strip i).1 (sub_pos.mpr (h.strip i).2)])

lemma allCritical {ρ : ι → ℂ} (h : ZeroList ρ) :
    (∀ i, (rotate (ρ i)).im = 0) ↔ RiemannHypothesis := by
  constructor
  · intro hall s hzero htriv hone
    obtain ⟨i, hi | hi⟩ := h.covers s hzero htriv hone
    · rw [hi]
      exact (sub_eq_zero.mp (hall i)).symm
    · rw [hi, Complex.sub_re, Complex.one_re]
      have ht : 1/2 - (ρ i).re = 0 := hall i
      linarith
  · intro hr i
    have hn : ¬∃ n : ℕ, ρ i = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have hp := h.upper i
      rw [hn] at hp
      norm_num [Complex.mul_im] at hp
    have ho : ρ i ≠ 1 := by
      intro he
      have hp := h.upper i
      rw [he, Complex.one_im] at hp
      exact lt_irrefl _ hp
    change 1/2 - (ρ i).re = 0
    rw [hr _ (h.root i) hn ho, sub_self]

/-- The printed prime and height factors, with no xi or zeta ratio in the definition. -/
def zohreProduct (ρ : ι → ℂ) : ℝ :=
  (∏' p : Nat.Primes, (1 - 1 / ((p : ℝ)^2 + (p : ℝ) + 1))^2) *
  ∏' i, (1 - (24 / (4*(ρ i).im^2 + 25))^2)

lemma product_eq (ρ : ι → ℂ) : zohreProduct ρ = M (fun i => rotate (ρ i)) := by
  unfold zohreProduct M P
  have hp : HasProd (fun p => (primeFactor p)^2) ((A / (π^2 / 6))^2) := by
    simpa only [pow_two] using primeProduct.mul primeProduct
  change (∏' p, (primeFactor p)^2) * _ = _
  rw [hp.tprod_eq, primeProduct.tprod_eq]
  congr 1
  apply tprod_congr
  intro i
  unfold height rotate
  rw [div_pow]
  norm_num

/-- Reduction of the prime-height criterion to the classical zero-list
and paired xi-product facts. The proof does not assume RH. -/
theorem criterion {ρ : ι → ℂ} (hz : ZeroList ρ)
    (hx : XiProducts (fun i => rotate (ρ i))) :
    zohreProduct ρ ≤ 8 / 15 ∧ (zohreProduct ρ = 8 / 15 ↔ RiemannHypothesis) := by
  rw [product_eq]
  have r := comparison (inStrip hz) hx
  exact ⟨r.1, r.2.trans (allCritical hz)⟩

/-- A proof of RH can be supplied separately to deduce equality. -/
theorem identity_of_RH {ρ : ι → ℂ} (hz : ZeroList ρ)
    (hx : XiProducts (fun i => rotate (ρ i))) (hr : RiemannHypothesis) :
    zohreProduct ρ = 8/15 :=
  (criterion hz hx).2.mpr hr

/-- Pass from the rotated variable back to the original complex zero. -/
lemma originalFactor (ρ : ℂ) :
    full (rotate ρ) = 1 - 36 / (6 + ρ * (1 - ρ))^2 := by
  have he : 4 * (rotate ρ)^2 + 25 = 4 * (6 + ρ * (1 - ρ)) := by
    apply Complex.ext <;> norm_num [rotate, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  unfold full
  rw [he, mul_pow, ← div_div]
  norm_num

/-- Equation (1) of the paper. This implication needs no RH hypothesis. -/
theorem fullIdentity {ρ : ι → ℂ} (hz : ZeroList ρ)
    (hx : XiProducts (fun i => rotate (ρ i))) :
    (∏' p : Nat.Primes, (1 - 1 / ((p : ℝ)^2 + (p : ℝ) + 1))^2) *
    (∏' i, ‖1 - 36 / (6 + ρ i * (1 - ρ i))^2‖) = (8 : ℝ) / 15 := by
  have hp : HasProd (fun p => (primeFactor p)^2) ((A / (π^2 / 6))^2) := by
    simpa only [pow_two] using primeProduct.mul primeProduct
  have hw := (fullProduct (inStrip hz) hx).tprod_eq
  simp only [originalFactor] at hw
  change (∏' p, (primeFactor p)^2) * _ = _
  rw [hp.tprod_eq, hw, ← primeProduct.tprod_eq]
  exact cancellation

end Zohre
