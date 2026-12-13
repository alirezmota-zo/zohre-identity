import Zohre.Corollary
import Zohre.Tails

/-! Reconstruction of the nontrivial zeta zeros from Zohre family data.
Ali Reza Motavalli, research draft. Developed with OpenAI ChatGPT.
The last theorem takes Mathlib RiemannHypothesis as an explicit argument.
For a closed proof see the separate combined certificate. -/

section PartSparse

/-! Finite linear reconstruction on the discrete set 1/2,1/3,...
All coefficients are independent of the sample values. -/
open Real Filter
noncomputable section
namespace Zohre.Recover

inductive Form where
  | lit (c : ℝ)
  | read (r : ℕ)
  | add (a b : Form)
  | scale (c : ℝ) (a : Form)

def Form.run (p : ℕ → ℝ) : Form → ℝ
  | .lit c => c
  | .read r => p r
  | .add a b => a.run p + b.run p
  | .scale c a => c * a.run p

def Form.cost : Form → ℝ
  | .lit _ => 0
  | .read _ => 1
  | .add a b => a.cost + b.cost
  | .scale c a => |c| * a.cost

theorem Form.stable (f : Form) (p q : ℕ → ℝ) (e : ℝ)
    (_he : 0 ≤ e) (h : ∀ n, |p n - q n| ≤ e) :
    |f.run p - f.run q| ≤ f.cost * e := by
  induction f with
  | lit c => simp [run, cost]
  | read r => simpa [run, cost] using h r
  | add a b ha hb =>
    simp only [run,cost,add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  | scale c f hf =>
    simp only [run, cost, ← mul_sub, abs_mul, mul_assoc]
    gcongr

def expo (r : ℕ) := 2*(r+1)^2 - 2
def node (i : ℕ) : ℝ := (i:ℝ)+2
def basis (r i : ℕ) : ℝ := (node i ^ expo r)⁻¹
def chooseRow (n : ℕ) (a e : ℝ) : ℕ := ⌈node n * |a| / e⌉₊

lemma node_pos (i : ℕ) : 0 < node i := by unfold node; positivity

lemma leak (n i : ℕ) (hi : n < i) (a e B : ℝ) (hB : |a| ≤ B) (he : 0 < e) :
    |(a * node n ^ expo (chooseRow n B e)) * basis (chooseRow n B e) i| ≤ e := by
  let r := chooseRow n B e
  have hx := node_pos n
  have hy := node_pos i
  have hr : node n * |a| ≤ (expo r : ℝ) * e := by
    apply (div_le_iff₀ he).mp
    have hi' : r ≤ expo r := by
      unfold expo
      have : r+2 ≤ 2*(r+1)^2 := by nlinarith
      omega
    refine le_trans (b := node n * |B| / e) ?_ ((Nat.le_ceil _).trans (Nat.cast_le.mpr hi'))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB.trans (le_abs_self B)) hx.le) he.le
  have hb : 1 + (node n)⁻¹ ≤ node i / node n := by
    rw [le_div_iff₀ hx,add_mul,inv_mul_cancel₀ hx.ne',one_mul]
    have : (n:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show n+1 ≤ i from hi)
    unfold node; linarith
  have hp : (expo r : ℝ) * (node n)⁻¹ ≤ (node i / node n)^expo r := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb (expo r))
    have := one_add_mul_le_pow (show -2 ≤ (node n)⁻¹ by linarith [inv_pos.mpr hx]) (expo r)
    linarith
  have ha : |a| ≤ (node i / node n)^expo r * e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp he.le)
    field_simp
    nlinarith
  change |a * node n ^ expo r * (node i ^ expo r)⁻¹| ≤ e
  rw [mul_assoc, ← div_eq_mul_inv, ← div_pow, ← inv_div, inv_pow, ← div_eq_mul_inv,
    abs_div, abs_of_pos (by positivity : 0 < (node i / node n)^expo r)]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])

/-- Descending elimination. The last pivot does not disturb earlier
(surviving lower index) data, because its contribution is subtracted. -/
def fit : ℕ → (ℕ → ℝ) → ℝ → ℝ → Form
  | 0, _, _, _ => .lit 0
  | n+1, f, e, B =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ expo r
    .add (.scale c (.read r)) (fit n (fun i => f i - c*basis r i) (e/2) (B+B*node n ^ expo r))

def cut (n : ℕ) (f : ℕ → ℝ) (i : ℕ) := if i < n then f i else (0:ℝ)

lemma fit_error (n : ℕ) (f : ℕ → ℝ) (e B : ℝ) (he : 0 < e) (hB : ∀ j, |f j| ≤ B) (i : ℕ) :
    |(fit n f e B).run (fun r => basis r i) - cut n f i| ≤ e := by
  induction n generalizing f e B with
  | zero => simpa [fit,Form.run,cut] using he.le
  | succ n ih =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ expo r
    let g := fun j => f j - c*basis r j
    have hg (j : ℕ) : |g j| ≤ B + B * node n ^ expo r := by
      apply (abs_sub _ _).trans
      refine add_le_add (hB j) ?_
      have hn := node_pos n
      have hj : 1 ≤ node j := by unfold node; linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hl : |basis r j| ≤ 1 := by
        have hp := one_le_pow₀ hj (n:=expo r)
        rw [basis,abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ hp
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) hl).trans ?_
      rw [show c = f n * node n ^ expo r from rfl,abs_mul,abs_of_pos (by positivity : 0 < node n ^ expo r)]
      exact mul_le_mul_of_nonneg_right (hB n) (by positivity)
    have hi := ih g (e/2) _ (by positivity) hg
    have step : |c*basis r i + cut n g i - cut (n+1) f i| ≤ e/2 := by
      rcases lt_trichotomy i n with h|h|h
      · simp [cut,h,Nat.lt_succ_of_lt h,g]; linarith
      · subst i
        have hn := node_pos n
        simp [cut,c,basis,(ne_of_gt hn)]; linarith
      · simp only [cut, ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_lt.mpr (show n+1 ≤ i from h)),add_zero,sub_zero]
        exact leak n i h (f n) (e/2) B (hB n) (by positivity)
    change |c * basis r i + (fit n g (e/2) (B+B*node n ^ expo r)).run (fun r => basis r i) - cut (n+1) f i| ≤ e
    rw [abs_le] at *
    constructor <;> linarith
end Zohre.Recover
end
end PartSparse

section PartFilter

/-! A polynomial threshold with one-sided tail estimates. -/
noncomputable section
namespace Zohre.Recover

def gate (a x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => let y := gate a x n; y + (x-a)*y*(1-y)

variable {x a d : ℝ}

theorem gate_bounds (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    0 ≤ gate a x n ∧ gate a x n ≤ 1 := by
  induction n with
  | zero => exact ⟨hx,hx'⟩
  | succ n ih =>
    simp only [gate]
    have h := mul_nonneg ih.1 (sub_nonneg.mpr ih.2)
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1+x-a by linarith) h, sq_nonneg (gate a x n)]
    · nlinarith [mul_nonneg (show 0 ≤ 1-x+a by linarith) h, sq_nonneg (1-gate a x n)]

lemma decay (hd : 0 < d) (hd' : d ≤ 1) (n : ℕ) :
    (1-d^2)^n * (1+(n:ℝ)*d^2) ≤ 1 := by
  have hz : 0 ≤ 1-d^2 := by nlinarith
  calc
    _ ≤ (1-d^2)^n * (1+d^2)^n := by
      exact mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by nlinarith) n) (by positivity)
    _ ≤ 1 := by
      rw [← mul_pow]
      apply pow_le_one₀ (by positivity)
      nlinarith [sq_nonneg (d^2)]

theorem gate_small (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (h : x ≤ a-d) (n : ℕ) :
    gate a x n ≤ x*(1-d^2)^n := by
  have hz : 0 ≤ 1-d^2 := by nlinarith
  induction n with
  | zero => simp [gate]
  | succ n ih =>
    have hb := gate_bounds ha ha' hx hx' n
    have hy : gate a x n ≤ x := ih.trans (mul_le_of_le_one_right hx
      (pow_le_one₀ hz (by nlinarith)))
    have h1 : d^2 ≤ (a-x)*(1-gate a x n) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hd.le (by linarith)
    simp only [gate,pow_succ, ← mul_assoc]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h1 hb.1] :
      _ ≤ gate a x n * (1-d^2)) (mul_le_mul_of_nonneg_right ih hz)

theorem gate_large (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (h : a+d ≤ x) (n : ℕ) :
    1-gate a x n ≤ (1-x)*(1-d^2)^n := by
  have hz : 0 ≤ 1-d^2 := by nlinarith
  induction n with
  | zero => simp [gate]
  | succ n ih =>
    have hb := gate_bounds ha ha' hx hx' n
    have hy : 1-gate a x n ≤ 1-x := ih.trans (mul_le_of_le_one_right (by linarith)
      (pow_le_one₀ hz (by nlinarith)))
    have h1 : d^2 ≤ (x-a)*gate a x n := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hd.le (by linarith)
    simp only [gate,pow_succ, ← mul_assoc]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hb.2)] :
      _ ≤ (1-gate a x n) * (1-d^2)) (mul_le_mul_of_nonneg_right ih hz)
end Zohre.Recover
end
end PartFilter

section PartArithmetic
/-! The signed logs of the prime products are positive Hausdorff moments.
The reconstruction below never queries zeta at an intermediate argument. -/
open Real Filter
open ArithmeticFunction hiding log
open scoped ComplexOrder
noncomputable section
namespace Zohre.Recover

def lnZ (s : ℝ) := log (riemannZeta (s:ℂ)).re
def term (s : ℝ) (n : ℕ) := vonMangoldt n / ((n:ℝ)^s * log n)
def mass (i : ℕ) := term 2 (i+2) - term 3 (i+2)
def sample (r : ℕ) := - log (pr (2*(r+1)^2))
def kernel (s : ℝ) (i : ℕ) := node i / (node i - 1) * (node i)^(2-s)

lemma terms {s : ℝ} (hs : 1 < s) :
    HasSum (fun i => term s (i+2)) (lnZ s) := by
  have su : Summable (term s) := by
    apply Summable.of_nonneg_of_le _ _ (Real.summable_one_div_nat_rpow.mpr hs)
    · intro n
      exact div_nonneg vonMangoldt_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (log_natCast_nonneg n))
    · intro n
      unfold term
      rw [mul_comm, ← div_div]
      have hv : vonMangoldt n / log n ≤ 1 := by
        by_cases h : log (n:ℝ) = 0
        · simp [h]
        exact (div_le_one ((log_natCast_nonneg n).lt_of_ne (Ne.symm h))).mpr vonMangoldt_le_log
      exact div_le_div_of_nonneg_right hv (by positivity)
  have h : HasSum (term s) (lnZ s) := by rw [lnZ,log_riemannZeta_eq hs]; exact su.hasSum
  rw [← hasSum_nat_add_iff' 2] at h
  simpa [Finset.sum_range_succ,term] using h

lemma term_mul (s : ℝ) (i : ℕ) :
    term s (i+2) = term 2 (i+2) * (node i)^(2-s) := by
  have hp := node_pos i
  unfold term
  push_cast
  rw [show (i:ℝ)+2 = node i from rfl, Real.rpow_sub hp]
  have hl := Real.log_pos (show 1 < node i by unfold node; linarith [Nat.cast_nonneg (α:=ℝ) i])
  field_simp

lemma mass_eq (i : ℕ) :
    mass i = term 2 (i+2)*((node i-1)/node i) := by
  rw [mass,term_mul 3 i,show (2:ℝ)-3= -1 by norm_num,Real.rpow_neg_one]
  have hp := node_pos i
  field_simp

lemma mass_nn (i : ℕ) : 0 ≤ mass i := by
  rw [mass_eq]
  have hx : 1 ≤ node i := by unfold node; linarith [Nat.cast_nonneg (α:=ℝ) i]
  exact mul_nonneg (div_nonneg vonMangoldt_nonneg
    (mul_nonneg (by positivity) (log_natCast_nonneg _)))
    (div_nonneg (by linarith) (node_pos _).le)

lemma mass_sum : HasSum mass (lnZ 2 - lnZ 3) :=
  (terms (s:=2) (by norm_num)).sub (terms (s:=3) (by norm_num))

lemma mass_bound : lnZ 2 - lnZ 3 ≤ 1 := by
  have hp : 0 ≤ lnZ 3 :=
    (terms (s:=3) (by norm_num)).nonneg (fun i => div_nonneg vonMangoldt_nonneg
      (mul_nonneg (by positivity) (log_natCast_nonneg _)))
  have hz : lnZ 2 = log (π^2/6) := by
    rw [lnZ,Complex.ofReal_ofNat,riemannZeta_two]
    norm_cast
  rw [hz]
  nlinarith [log_le_sub_one_of_pos (show 0 < π^2/6 by positivity),Real.pi_lt_d4,Real.pi_pos]

lemma norm_re {z : ℂ} (h : 0 < z) : ‖z‖ = z.re := by
  simpa using congrArg Complex.re (Complex.norm_of_nonneg' h.le)

lemma sample_sum (r : ℕ) :
    HasSum (fun i => mass i * basis r i) (sample r) := by
  let n := 2*(r+1)^2
  have hn : 2 ≤ n := by unfold n; nlinarith [Nat.zero_le r]
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h : sample r = lnZ n - lnZ (n+1) := by
    have hp' := congrArg norm (pr_eq n hn)
    have pos : 0 < pr n := Complex.zero_lt_real.mp ((pr_eq n hn).symm ▸ ppos n hn)
    have h1 := Complex.pos_iff.mp (zpos n hn)
    have h2 := Complex.pos_iff.mp (zpos (n+1) (by omega))
    rw [Complex.norm_of_nonneg pos.le,pval,← Nat.cast_succ,norm_div,
      norm_re (zpos n hn),norm_re (zpos (n+1) (by omega))] at hp'
    change -log (pr n) = _
    rw [hp', log_div h2.1.ne' h1.1.ne', neg_sub,lnZ,lnZ, ← Nat.cast_succ]
    simp
  rw [h]
  apply ((terms hn').sub (terms (s:=(n:ℝ)+1) (by linarith))).congr_fun
  intro i
  rw [mass_eq,basis,term_mul (n:ℝ),term_mul ((n:ℝ)+1)]
  have ha : (2:ℝ)-n = -(expo r:ℝ) := by
    unfold expo
    change (2:ℝ)-n = -((↑(n-2):ℝ))
    rw [Nat.cast_sub hn]; norm_num
  rw [show (2:ℝ)-((n:ℝ)+1) = 2-n-1 by ring, Real.rpow_sub (node_pos _) (2-(n:ℝ)) 1,
    Real.rpow_one,ha,Real.rpow_neg (node_pos i).le,Real.rpow_natCast]
  have hn0 := node_pos i
  field_simp

lemma kernel_sum (s : ℝ) (hs : 3 ≤ s) :
    HasSum (fun i => mass i * kernel s i) (lnZ s) := by
  apply (terms (s:=s) (by linarith)).congr_fun
  intro i
  rw [mass_eq,kernel,term_mul s]
  have h := node_pos i
  have h' : 0 < node i-1 := by unfold node; linarith [Nat.cast_nonneg (α:=ℝ) i]
  field_simp

lemma kernel_bound (s : ℝ) (hs : 3 ≤ s) (i : ℕ) : |kernel s i| ≤ 2 / node i := by
  have h : 2 ≤ node i := by unfold node; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hm : 0 < node i-1 := by linarith
  have hp := node_pos i
  unfold kernel
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * node i ^ (-(1:ℝ)) := by
      apply mul_le_mul ((div_le_iff₀ hm).mpr (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity) (by norm_num)
    _ = _ := by rw [Real.rpow_neg_one,div_eq_mul_inv]

lemma fit_sum (n : ℕ) (f : ℕ → ℝ) (e B : ℝ) :
    HasSum (fun i => mass i * (fit n f e B).run (fun r => basis r i))
      ((fit n f e B).run sample) := by
  induction n generalizing f e B with
  | zero => simp [fit,Form.run]
  | succ n ih =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ expo r
    have h := ((sample_sum r).mul_left c).add (ih (fun i => f i-c*basis r i) (e/2) (B+B*node n ^ expo r))
    apply h.congr_fun
    intro i
    simp only [fit,Form.run,c,r]
    ring

def predict (s e : ℝ) := fit ⌈4/e⌉₊ (kernel s) (e/2) 1

theorem predict_error (s e : ℝ) (hs : 3 ≤ s) (he : 0 < e) :
    |(predict s e).run sample - lnZ s| ≤ e := by
  let n := ⌈4/e⌉₊
  have ha := (fit_sum n (kernel s) (e/2) 1).sub (kernel_sum s hs)
  have hu := mass_sum.mul_right e
  have hh : ∀ i, |mass i * (predict s e).run (fun r => basis r i) - mass i * kernel s i|
      ≤ mass i * e := by
    intro i
    rw [← mul_sub, abs_mul, abs_of_nonneg (mass_nn i)]
    apply mul_le_mul_of_nonneg_left _ (mass_nn i)
    have h := fit_error n (kernel s) (e/2) 1 (by positivity) (fun j =>
      (kernel_bound s hs j).trans ((div_le_one (node_pos j)).mpr (by unfold node; simp))) i
    change |(fit n (kernel s) (e/2) 1).run _ - kernel s i| ≤ e
    by_cases hj : i < n
    · rw [cut,ite_eq_left hj] at h
      exact h.trans (by linarith)
    rw [cut,ite_eq_right hj,sub_zero] at h
    have hp : 4/e ≤ node i := by
      have hb := Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_gt hj)
      unfold node
      exact (Nat.le_ceil _).trans (by change (n:ℝ) ≤ _; linarith)
    have ht : 2 / node i ≤ e/2 := by
      rw [div_le_iff₀ (node_pos i)]
      nlinarith [(div_le_iff₀ he).mp hp]
    exact (abs_sub _ _).trans ((add_le_add h ((kernel_bound s hs i).trans ht)).trans (by linarith))
  have hle : (lnZ 2-lnZ 3)*e ≤ e := mul_le_of_le_one_left he.le mass_bound
  apply abs_le.mpr
  exact ⟨(neg_le_neg hle).trans (hasSum_le (fun i => (abs_le.mp (hh i)).1) hu.neg ha),
    (hasSum_le (fun i => (abs_le.mp (hh i)).2) ha hu).trans hle⟩
end Zohre.Recover
end
end PartArithmetic

section PartSpectrum

/-! A shifted logarithmic transform of the actual analytic zero divisor. -/
open Real Filter
open scoped ComplexOrder Topology
noncomputable section
namespace Zohre.Recover

def u (t : ℝ) := (t^2 + 25/4)⁻¹
def ht (i : Upper) := (rho i).im
def z (i : Upper) := u (ht i)
lemma upos (t : ℝ) : 0 < u t := by unfold u; positivity
lemma uone (t : ℝ) : u t ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
lemma zp (i : Upper) : 0 < z i := upos _
lemma zu (i : Upper) : z i ≤ 1 := uone _
lemma zsum (s : Finset Upper) : ∑ i ∈ s, z i ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((log_moment s).trans ?_)
  · unfold z u ht
    rw [← one_div]
    field_simp
    nlinarith [sq_nonneg (rho i).im]
  · linarith [log_le_sub_one_of_pos (show 0 < π/3 by positivity), pi_lt_d4]

def shiftS (t : ℝ) := (1+√(25+4*t))/2
lemma shift_ge (t : ℝ) (h : 0 ≤ t) : 3 ≤ shiftS t := by
  unfold shiftS
  nlinarith [sq_sqrt (by linarith : 0 ≤ 25+4*t),sqrt_nonneg (25+4*t)]
lemma shift_mul (t : ℝ) (h : 0 ≤ t) : shiftS t * (shiftS t - 1) = 6+t := by
  unfold shiftS
  nlinarith [sq_sqrt (by linarith : 0 ≤ 25+4*t)]

def normal (s : ℝ) := log ‖(s:ℂ)*(s-1)*Complex.Gammaℝ s‖
def logX (s : ℝ) := log ‖X s‖
lemma gamma_ne (s : ℝ) (h : 3 ≤ s) : (s:ℂ)*(s-1)*Complex.Gammaℝ s ≠ 0 := by
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
  have hs' : (s:ℂ) ≠ 1 := by exact_mod_cast (show s ≠ 1 by linarith)
  exact mul_ne_zero (mul_ne_zero hs (sub_ne_zero.mpr hs'))
    (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
lemma Xne (s : ℝ) (h : 3 ≤ s) : X s ≠ 0 := by
  have hs : 1 < (s:ℂ).re := by simp; linarith
  rw [X_eq hs]
  exact mul_ne_zero (gamma_ne s h) (riemannZeta_ne_zero_of_one_lt_re hs)
lemma logX_eq (s : ℝ) (h : 3 ≤ s) : logX s = normal s + lnZ s := by
  have hs : 1 < (s:ℂ).re := by simp; linarith
  rw [logX,X_eq hs,norm_mul,log_mul (norm_ne_zero_iff.mpr (gamma_ne s h))
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)),
    norm_re (riemannZeta_pos_of_one_lt (show 1 < s by linarith))]
  rfl

def atom (t x : ℝ) := log (1+t*x)

lemma spectral (rh : RiemannHypothesis) (t : ℝ) (h : 0 ≤ t) :
    HasSum (fun i => atom t (z i)) (logX (shiftS t)-logX 3) := by
  have hc (i : Upper) : rho i*(1-rho i) = ((ht i : ℂ)^2 + 1/4) := by
    have he : 1/2 - (rho i).re = 0 := (allCritical zeros).mpr rh i
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,ht,← sub_eq_zero.mp he] <;> ring
  have hx : HasProd (fun i => 1+t*z i) (‖X (shiftS t)‖ / ‖X ((3:ℝ):ℂ)‖) := by
    rw [← norm_div]
    apply (cquotient (hadamard (shiftS t)) (hadamard ((3:ℝ):ℂ)) (Xne 3 le_rfl)).norm.congr_fun
    intro i
    have h1 : ((shiftS t:ℝ):ℂ)*(shiftS t-1) = 6 + (t:ℂ) := by exact_mod_cast shift_mul t h
    have hn : 0 ≤ 1+t*z i := by have := zp i; positivity
    rw [← Complex.norm_of_nonneg hn, hc, h1]
    congr 1
    have alg (a b : ℂ) (ha : a ≠ 0) (ha' : a+6 ≠ 0) :
        1+b*(a+6)⁻¹ = (1+(6+b)/a)/(1+3*(3-1)/a) := by
      have he : 1+3*(3-1)/a = (a+6)/a := by field_simp; ring
      rw [he]
      field_simp
      ring
    unfold z u
    push_cast
    rw [show (ht i:ℂ)^2 + 25/4 = ((ht i:ℂ)^2 + 1/4)+6 by ring]
    apply alg
    · have hh : ((↑((ht i)^2 + 1/4 : ℝ)):ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at hh; exact hh
    · have hh : ((↑((ht i)^2 + 1/4 + 6 : ℝ)):ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at hh; exact hh
  have h1 := norm_ne_zero_iff.mpr (Xne _ (shift_ge t h))
  have h2 := norm_ne_zero_iff.mpr (Xne 3 le_rfl)
  rw [logX,logX, ← log_div h1 h2]
  apply ((continuousAt_log (div_ne_zero h1 h2)).tendsto.comp hx).congr'
  filter_upwards with s
  exact Real.log_prod (s:=s) (f:=fun i => 1+t*z i)
    (fun i _ => by have := zp i; positivity)

abbrev Scheme := ℝ → Form
def Good (c : Scheme) (f : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ s : Finset Upper in atTop,
    |(c e).run sample - ∑ i ∈ s, f (z i)| ≤ e

def logScheme (t : ℝ) : Scheme := fun e =>
  .add (.lit (normal (shiftS t)-normal 3))
    (.add (predict (shiftS t) (e/4)) (.scale (-1) (predict 3 (e/4))))

lemma logGood (rh : RiemannHypothesis) (t : ℝ) (h : 0 ≤ t) :
    Good (logScheme t) (atom t) := by
  intro e he
  have h1 := predict_error (shiftS t) (e/4) (shift_ge t h) (by positivity)
  have h2 := predict_error 3 (e/4) le_rfl (by positivity)
  have h3 := (Metric.tendsto_nhds.mp (spectral rh t h)) (e/2) (by positivity)
  filter_upwards [h3] with s hs
  rw [Real.dist_eq,logX_eq _ (shift_ge t h),logX_eq _ le_rfl,abs_lt] at hs
  rw [abs_le] at h1 h2
  simp only [logScheme,Form.run]
  rw [abs_le]
  constructor <;> linarith
end Zohre.Recover
end
end PartSpectrum

section PartMoments

/-! Finite-difference calculus with a global weighted error bound. -/
open Real Filter
noncomputable section
namespace Zohre.Recover

def plus (A B : Scheme) : Scheme := fun e => .add (A (e/2)) (B (e/2))
def times (c : ℝ) (A : Scheme) : Scheme := fun e => .scale c (A (e/(|c|+1)))
def diff (A B : Scheme) (h : ℝ) := times (1/h) (plus A (times (-1) B))
def near (A : ℝ → Scheme) : Scheme := fun e => A (e/2) (e/2)

variable {A B : Scheme} {f g : ℝ → ℝ}

lemma Good.plus (a : Good A f) (b : Good B g) :
    Good (Recover.plus A B) (fun x => f x + g x) := by
  intro e he
  filter_upwards [a _ (half_pos he),b _ (half_pos he)] with s h1 h2
  simp only [Recover.plus,Form.run,Finset.sum_add_distrib]
  rw [abs_le] at *
  constructor <;> linarith

lemma Good.times (a : Good A f) (c : ℝ) :
    Good (Recover.times c A) (fun x => c * f x) := by
  intro e he
  filter_upwards [a (e/(|c|+1)) (by positivity)] with s hs
  simp only [Recover.times,Form.run,← Finset.mul_sum,← mul_sub,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left hs (abs_nonneg c))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

lemma Good.diff (a : Good A f) (b : Good B g) (h : ℝ) :
    Good (Recover.diff A B h) (fun x => (f x - g x)/h) := by
  simpa [Recover.diff,div_eq_mul_inv,sub_eq_add_neg,mul_comm] using
    (a.plus (b.times (-1))).times (1/h)

lemma near_good (C : ℝ → Scheme) (G : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (h : ∀ d, 0 < d → Good (C d) (G d))
    (herr : ∀ d, 0 < d → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |G d x - F x| ≤ d*x) :
    Good (near C) F := by
  intro e he
  filter_upwards [h _ (half_pos he) _ (half_pos he)] with s hs
  have hb : |(∑ i ∈ s, G (e/2) (z i)) - ∑ i ∈ s, F (z i)| ≤ e/2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun i _ => herr _ (half_pos he) _ (zp i).le (zu i))).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) (zsum s)
  unfold near
  rw [abs_le] at *
  constructor <;> linarith

def R (n : ℕ) (t x : ℝ) := x^(n+1) / (1+t*x)

lemma Rgap (n : ℕ) (t d x : ℝ) (ht : 0 ≤ t) (hd : 0 < d)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ R n t x - R n (t+d) x ∧ R n t x - R n (t+d) x ≤ d*x := by
  have h : R n t x - R n (t+d) x =
      (d*x)*x^(n+1)/((1+t*x)*(1+(t+d)*x)) := by
    unfold R
    field_simp
    ring
  rw [h]
  have ha : 1 ≤ 1+t*x := le_add_of_nonneg_right (by positivity)
  have hb : 1 ≤ 1+(t+d)*x := le_add_of_nonneg_right (by positivity)
  exact ⟨by positivity, (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le ha hb)).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx hx'))⟩

def moments : ℕ → ℝ → Scheme
  | 0, t => near (fun d => diff (logScheme (t+d)) (logScheme t) d)
  | n+1, t => near (fun d => diff (moments n 0) (moments n (t+d)) (t+d))

theorem moments_good (rh : RiemannHypothesis) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Good (moments n t) (R n t) := by
  induction n generalizing t with
  | zero =>
    rw [moments]
    refine near_good _ (fun d x => (atom (t+d) x - atom t x)/d) _
      (fun d hd => (logGood rh _ (by positivity)).diff (logGood rh _ ht) _) ?_
    intro d hd x hx hx'
    have ha : 0 < 1+(t+d)*x := by positivity
    have hb : 0 < 1+t*x := by positivity
    have hp := div_pos ha hb
    have h := Rgap 0 t d x ht hd hx hx'
    have h1 : (atom (t+d) x - atom t x)/d ≤ R 0 t x := by
      rw [atom,atom,← log_div ha.ne' hb.ne',div_le_iff₀ hd]
      refine (log_le_sub_one_of_pos hp).trans (le_of_eq ?_)
      unfold R; field_simp; ring
    have h2 : R 0 (t+d) x ≤ (atom (t+d) x - atom t x)/d := by
      rw [atom,atom,← log_div ha.ne' hb.ne',le_div_iff₀ hd]
      refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos hp)
      rw [inv_div]
      unfold R; field_simp; ring
    rw [abs_le]; constructor <;> linarith [h.2,mul_nonneg hd.le hx]
  | succ n ih =>
    rw [moments]
    refine near_good _ (fun d x => (R n 0 x - R n (t+d) x)/(t+d)) _
      (fun d hd => (ih _ le_rfl).diff (ih _ (by positivity)) _) ?_
    intro d hd x hx hx'
    have he : (R n 0 x - R n (t+d) x)/(t+d) = R (n+1) (t+d) x := by
      unfold R
      rw [zero_mul,add_zero,div_one,pow_succ x (n+1)]
      field_simp
      ring
    rw [he, abs_sub_comm, abs_of_nonneg (Rgap _ _ _ _ ht hd hx hx').1]
    exact (Rgap _ _ _ _ ht hd hx hx').2

/-! Continuation form of multiplication by a polynomial. -/
inductive Expr
  | X
  | const (a : ℝ)
  | add (p q : Expr)
  | mul (p q : Expr)

def Expr.val (x : ℝ) : Expr → ℝ
  | .X => x
  | .const a => a
  | .add p q => p.val x + q.val x
  | .mul p q => p.val x * q.val x

def Expr.act : Expr → (ℕ → Scheme) → (ℕ → Scheme)
  | .X, F, n => F (n+1)
  | .const c, F, n => times c (F n)
  | .add p q, F, n => plus (p.act F n) (q.act F n)
  | .mul p q, F, n => p.act (q.act F) n

lemma Expr.correct (p : Expr) (F : ℕ → Scheme) (g : ℝ → ℝ)
    (h : ∀ n, Good (F n) (fun x => x^(n+1)*g x)) (n : ℕ) :
    Good (p.act F n) (fun x => x^(n+1)*(p.val x * g x)) := by
  induction p generalizing F g n with
  | X => simp only [act,val, ← mul_assoc, ← pow_succ]; exact h (n+1)
  | const c => simpa only [act,val,mul_left_comm c] using (h n).times c
  | add p q hp hq =>
    simpa only [act,val,add_mul,mul_add] using (hp F g h n).plus (hq F g h n)
  | mul p q hp hq =>
    simpa only [act,val,mul_assoc] using hp _ _ (hq F g h) n

def poly (a : ℝ) : ℕ → Expr
  | 0 => .const 1
  | n+1 =>
    let p := poly a n
    .add p (.mul (.mul (.add .X (.const (-a))) p)
      (.add (.const 1) (.mul (.const (-1)) (.mul .X p))))

lemma poly_eq (a x : ℝ) (n : ℕ) : x*(poly a n).val x = gate a x n := by
  induction n with
  | zero => simp [poly,gate,Expr.val]
  | succ n ih => simp only [poly,gate,Expr.val,← ih]; ring

def estimate (a : ℝ) (n : ℕ) := (poly a n).act (fun k => moments k 0) 0
theorem estimate_good (rh : RiemannHypothesis) (a : ℝ) (n : ℕ) :
    Good (estimate a n) (fun x => gate a x n) := by
  have h (k : ℕ) : Good (moments k 0) (fun x => x^(k+1)*(1:ℝ)) := by
    have he : R k 0 = fun x : ℝ => x^(k+1)*1 := by funext x; simp [R]
    rw [← he]; exact moments_good rh k 0 le_rfl
  simpa [estimate,poly_eq] using (poly a n).correct _ _ h 0
end Zohre.Recover
end
end PartMoments

section PartRank

/-! Order statistics with multiplicity. The rank parameter k is zero based.
No minimum spacing between distinct zeros is used anywhere. -/
open Filter Real
noncomputable section
namespace Zohre.Recover

structure Ranked (k : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  below : ∃ s : Finset Upper, s.card ≤ k ∧ ∀ i, i ∉ s → t ≤ ht i
  through : ∃ s : Finset Upper, s.card = k+1 ∧ ∀ i ∈ s, ht i ≤ t

lemma u_anti {t v : ℝ} (ht : 0 ≤ t) (h : t ≤ v) : u v ≤ u t :=
  inv_anti₀ (by positivity : 0 < t^2+25/4) (by nlinarith)

def rounds (k : ℕ) (d : ℝ) := ⌈(8*((k:ℝ)+1))/d^2⌉₊
def query (k : ℕ) (a d : ℝ) := estimate a (rounds k d) (1/8)

lemma round_bound (k : ℕ) (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    ((k:ℝ)+1) * (1-d^2)^rounds k d ≤ 1/8 := by
  have ha : 8*((k:ℝ)+1) ≤ (rounds k d:ℝ)*d^2 :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hz : 0 ≤ (1-d^2)^rounds k d := pow_nonneg (by nlinarith) _
  nlinarith [mul_le_mul_of_nonneg_left ha hz, decay hd hd' (rounds k d)]

def Accept (k : ℕ) (v : ℝ) := (k:ℝ)+1/2 < v

theorem test (rh : RiemannHypothesis) {k : ℕ} {t : ℝ} (ht' : Ranked k t)
    (a d v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hv : |v - (query k a d).run sample| ≤ 1/8) :
    (a+d ≤ u t → Accept k v) ∧ (u t ≤ a-d → ¬Accept k v) := by
  classical
  let n := rounds k d
  let w := (1-d^2)^n
  have hw : 0 ≤ w := pow_nonneg (by nlinarith) _
  have hw' : ((k:ℝ)+1)*w ≤ 1/8 := round_bound k d hd hd'
  have herr : ∀ᶠ s : Finset Upper in atTop,
      |v - ∑ i ∈ s, gate a (z i) n| ≤ 1/4 := by
    filter_upwards [estimate_good rh a n (1/8) (by norm_num)] with s hs
    change |(query k a d).run sample - _| ≤ _ at hs
    rw [abs_le] at *
    constructor <;> linarith
  have hb (i : Upper) := gate_bounds ha ha' (zp i).le (zu i) n
  constructor
  · intro h
    obtain ⟨b,bc,bs⟩ := ht'.through
    obtain ⟨s,hs,hb'⟩ := (herr.and (eventually_ge_atTop b)).exists
    have hl : ∑ _i ∈ b, (1-w) ≤ ∑ i ∈ s, gate a (z i) n := by
      refine le_trans (Finset.sum_le_sum fun i hi => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hb' (fun i _ _ => (hb i).1))
      have hx : a+d ≤ z i := h.trans (u_anti (zeros.upper i).le (bs i hi))
      have hy := gate_large ha ha' (zp i).le (zu i) hd hd' hx n
      have : (1-z i)*w ≤ w := mul_le_of_le_one_left hw (by linarith [zp i])
      change 1 - gate a (z i) n ≤ (1-z i)*w at hy
      linarith
    rw [Finset.sum_const,nsmul_eq_mul,bc,Nat.cast_add,Nat.cast_one] at hl
    rw [abs_le] at hs
    unfold Accept
    nlinarith
  · intro h
    obtain ⟨b,bc,bs⟩ := ht'.below
    obtain ⟨s,hs,hb'⟩ := (herr.and (eventually_ge_atTop b)).exists
    have hu : ∑ i ∈ s, gate a (z i) n ≤ (k:ℝ)+w := by
      rw [← Finset.sum_sdiff hb',add_comm]
      apply add_le_add
      · refine le_trans (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => (hb i).2) ?_
        simpa using (Nat.cast_le (α:=ℝ)).mpr bc
      · refine le_trans (Finset.sum_le_sum (g:=fun i => z i * w) fun i hi => ?_) ?_
        · have hx : z i ≤ a-d :=
            (u_anti ht'.pos.le (bs i (Finset.mem_sdiff.mp hi).2)).trans h
          exact gate_small ha ha' (zp i).le (zu i) hd hd' hx n
        · rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left hw (zsum _)
    rw [abs_le] at hs
    unfold Accept
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hw]

end Zohre.Recover
end
end PartRank

section PartGrid
open Filter Real
open scoped Topology
noncomputable section
namespace Zohre.Recover
open Classical

def step (M : ℕ) : ℝ := 1/(M:ℝ)
def trial (M j : ℕ) : ℝ := (j:ℝ)*step M
def gap (M : ℕ) : ℝ := (step M)^2 / (((M:ℝ)+1)^2+25/4)^2
def readout (k M j : ℕ) : Form := query k (u (trial M j)) (gap M)
def passes (k M : ℕ) (v : ℕ → ℝ) :=
  (Finset.range (M^2+1)).filter (fun j => Accept k (v j))
def decode (k M : ℕ) (v : ℕ → ℝ) : ℝ :=
  if h : (passes k M v).Nonempty then trial M ((passes k M v).min' h) else 0

def scan (p : ℕ → ℝ) (k M j : ℕ) := (readout k M j).run p
def recover (p : ℕ → ℝ) (k M : ℕ) := decode k M (scan p k M)

def Accurate (k M : ℕ) (v : ℕ → ℝ) :=
  ∀ j, j ≤ M^2 → |v j - scan sample k M j| ≤ 1/8

lemma exact_accurate (k M : ℕ) : Accurate k M (scan sample k M) := by
  intro j hj; simp

lemma step_bounds {M : ℕ} (hm : 1 ≤ M) : 0 < step M ∧ step M ≤ 1 := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hm
  rw [step]
  exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).mpr h⟩

lemma trial_bounds {j M : ℕ} (hm : 1 ≤ M) (hj : j ≤ M^2) :
    0 ≤ trial M j ∧ trial M j ≤ M := by
  have h : 0 < (M:ℝ) := by exact_mod_cast hm
  rw [trial, step, ← mul_div_assoc, mul_one]
  exact ⟨by positivity, (div_le_iff₀ h).mpr (by rw [← sq]; exact_mod_cast hj)⟩

lemma gap_bounds {M : ℕ} (hm : 1 ≤ M) : 0 < gap M ∧ gap M ≤ 1 := by
  obtain ⟨h,h'⟩ := step_bounds hm
  have ha : (1:ℝ) ≤ ((M:ℝ)+1)^2+25/4 := by nlinarith [sq_nonneg ((M:ℝ)+1)]
  exact ⟨by unfold gap; positivity,
    (div_le_one (by positivity)).mpr (by nlinarith)⟩

lemma separated {M : ℕ} (hm : 1 ≤ M) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ M) :
    u (y+step M) + gap M ≤ u y := by
  have ⟨h,h'⟩ := step_bounds hm
  rw [← le_sub_iff_add_le']
  have diff : u y - u (y+step M) = ((y+step M)^2-y^2) /
      (((y+step M)^2+25/4)*(y^2+25/4)) := by
    unfold u
    field_simp
    ring
  rw [diff,gap, sq (((M:ℝ)+1)^2+25/4)]
  apply div_le_div₀ (by nlinarith) (by nlinarith) (by positivity) _
  gcongr; linarith

lemma grid_test (rh : RiemannHypothesis) {k M : ℕ} {t : ℝ} (h : Ranked k t)
    (hm : 1 ≤ M) {v : ℕ → ℝ} (hv : Accurate k M v) (j : ℕ) (hj : j ≤ M^2) :
    (t + step M ≤ trial M j → j ∈ passes k M v) ∧
    (trial M j + step M ≤ t → j ∉ passes k M v) := by
  obtain ⟨hy,hy'⟩ := trial_bounds hm hj
  have hd := gap_bounds hm
  have hs := test rh h (u (trial M j)) (gap M) (v j) (upos _).le (uone _)
    hd.1 hd.2 (hv j hj)
  simp only [passes,Finset.mem_filter,Finset.mem_range, Nat.lt_succ_iff,hj,true_and]
  constructor
  · intro ha
    have hp := (step_bounds hm).1
    have he := separated hm t h.pos.le (by linarith)
    exact hs.1 ((add_le_add_left (u_anti (add_nonneg h.pos.le hp.le) ha) _).trans he)
  · intro ha
    apply hs.2
    rw [le_sub_iff_add_le]
    exact (add_le_add_left (u_anti (add_nonneg hy (step_bounds hm).1.le) ha) _).trans
      (separated hm _ hy hy')

theorem certify (rh : RiemannHypothesis) {k M : ℕ} {t : ℝ} (h : Ranked k t)
    (hm : 1 ≤ M) {v : ℕ → ℝ} (hv : Accurate k M v) (hn : (passes k M v).Nonempty) :
    |decode k M v - t| ≤ 2 / (M:ℝ) := by
  let j := (passes k M v).min' hn
  have hj : j ∈ passes k M v := Finset.min'_mem _ _
  have hj' : j ≤ M^2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have low := lt_of_not_ge (fun he => (grid_test rh h hm hv j hj').2 he hj)
  have high : trial M j ≤ t + 2*step M := by
    by_cases hz : j = 0
    · rw [hz,trial,Nat.cast_zero,zero_mul]; linarith [h.pos,(step_bounds hm).1]
    have hn' : j-1 ∉ passes k M v := by
      intro hjm
      have : j ≤ j-1 := Finset.min'_le _ _ hjm
      omega
    have hi := lt_of_not_ge (fun he => hn' ((grid_test rh h hm hv (j-1) (by omega)).1 he))
    have he : trial M (j-1) = trial M j - step M := by
      rw [trial,trial,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]; ring
    linarith
  rw [decode,dite_eq_left hn,abs_le]
  change -(2/(M:ℝ)) ≤ trial M j - t ∧ trial M j - t ≤ 2/(M:ℝ)
  rw [show 2/(M:ℝ)=2*step M by unfold step; ring]
  constructor <;> linarith [(step_bounds hm).1]

theorem complete (rh : RiemannHypothesis) {k M : ℕ} {t : ℝ} (h : Ranked k t)
    (hm : 1 ≤ M) {v : ℕ → ℝ} (hv : Accurate k M v) (ht : t+1 ≤ M) :
    (passes k M v).Nonempty := by
  have hx : 0 < (M:ℝ) := by exact_mod_cast hm
  refine ⟨M^2, (grid_test rh h hm hv _ le_rfl).1 ?_⟩
  have ht' : trial M (M^2) = M := by
    rw [trial,step,Nat.cast_pow]; field_simp
  rw [ht']
  linarith [(step_bounds hm).2]

theorem error_bound (rh : RiemannHypothesis) {k M : ℕ} {t : ℝ} (h : Ranked k t)
    (hm : 1 ≤ M) (ht : t+1 ≤ M) :
    |recover sample k M - t| ≤ 2 / (M:ℝ) :=
  certify rh h hm (exact_accurate k M) (complete rh h hm (exact_accurate k M) ht)

theorem convergence (rh : RiemannHypothesis) {k : ℕ} {t : ℝ} (h : Ranked k t) :
    Tendsto (recover sample k) atTop (𝓝 t) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (t+1)), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (2/e))] with M hm ht hb
  rw [Real.dist_eq]
  exact (error_bound rh h hm ht).trans_lt ((div_lt_comm₀ (by exact_mod_cast hm) he).mpr hb)
end Zohre.Recover
end
end PartGrid

section PartAll

open Filter Real
noncomputable section
namespace Zohre.Recover
open Classical

lemma lnZ_range (s : ℝ) (hs : 3 ≤ s) : 0 ≤ lnZ s ∧ lnZ s ≤ 1 := by
  constructor
  · exact (terms (s:=s) (by linarith)).nonneg (fun i => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (by positivity) (log_natCast_nonneg _)))
  · refine (hasSum_le (fun i => ?_) (kernel_sum s hs) mass_sum).trans mass_bound
    have hn : 2 ≤ node i := by unfold node; linarith [Nat.cast_nonneg (α:=ℝ) i]
    exact mul_le_of_le_one_right (mass_nn i) ((le_abs_self _).trans
      ((kernel_bound s hs i).trans ((div_le_one (node_pos i)).mpr hn)))

lemma normal_eq (s : ℝ) (hs : 3 ≤ s) :
    normal s = log s + log (s-1) + log ‖Complex.Gammaℝ s‖ := by
  have h : 0 < s := by linarith
  have h' : 0 < s-1 := by linarith
  have hh := norm_ne_zero_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos
    (s:=(s:ℂ)) (by simpa using h))
  rw [normal,norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg h.le,Complex.norm_of_nonneg h'.le,
    log_mul (mul_ne_zero h.ne' h'.ne') hh,log_mul h.ne' h'.ne']

lemma normal_growth (s : ℝ) (hs : 3 ≤ s) :
    log (s/(2*π)) ≤ normal (s+2) - normal s := by
  have h : 0 < s := by linarith
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hh := norm_ne_zero_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos
    (s:=(s:ℂ)) (by simpa using h))
  have he : ‖Complex.Gammaℝ ((s+2:ℝ):ℂ)‖ =
      ‖Complex.Gammaℝ s‖*(s/(2*π)) := by
    rw [Complex.ofReal_add,Complex.ofReal_ofNat,Complex.Gammaℝ_add_two hn,
      norm_div,norm_div,norm_mul,Complex.norm_of_nonneg h.le,Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le]
    ring
  rw [normal_eq _ (by linarith : 3 ≤ s+2), normal_eq _ hs,he,
    log_mul hh (by positivity)]
  linarith [log_le_log h (by linarith : s ≤ s+2),
    log_le_log (show 0 < s-1 by linarith) (by linarith : s-1 ≤ s+2-1)]

def par (s : ℝ) := s*(s-1)-6

lemma along (rh : RiemannHypothesis) (s : ℝ) (hs : 3 ≤ s) :
    HasSum (fun i => atom (par s) (z i)) (logX s-logX 3) := by
  have hp : 0 ≤ par s := by unfold par; nlinarith
  have he : shiftS (par s) = s := by
    unfold shiftS par
    rw [show 25+4*(s*(s-1)-6)=(2*s-1)^2 by ring, sqrt_sq (by linarith)]
    ring
  simpa only [he] using spectral rh (par s) hp

lemma increment (s x : ℝ) (hs : 3 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    atom (par (s+2)) x - atom (par s) x ≤ log 16 := by
  have ha : 0 ≤ par s := by unfold par; nlinarith
  have hb : 0 ≤ par (s+2) := by unfold par; nlinarith
  have hc : par (s+2) ≤ 16*(par s)+15 := by unfold par; nlinarith
  rw [atom,atom,← log_div (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hc hx]

/-- Elementary proof that the order statistic exists at every rank. -/
theorem infinite (rh : RiemannHypothesis) : Infinite Upper := by
  refine ⟨fun hfin => ?_⟩
  let : Fintype Upper := Fintype.ofFinite Upper
  let B := (Fintype.card Upper:ℝ)*log 16
  let s := 3 + 2*π*exp (B+1)
  have hs : 3 ≤ s := by unfold s; linarith [show 0 < 2*π*exp (B+1) by positivity]
  have hh : B+1 < log (s/(2*π)) := by
    rw [Real.lt_log_iff_exp_lt (div_pos (by linarith : 0 < s) (by positivity))]
    rw [lt_div_iff₀ (by positivity)]
    unfold s; nlinarith
  have hu : logX (s+2) - logX s ≤ B := by
    have hd := (along rh (s+2) (by linarith)).sub (along rh s hs)
    rw [← sub_sub_sub_cancel_right (logX (s+2)) (logX s) (logX 3), ← hd.tsum_eq, tsum_fintype]
    refine (Finset.sum_le_sum (fun i _ => increment s (z i) hs (zp i).le (zu i))).trans ?_
    simp [B]
  rw [logX_eq _ (by linarith : 3 ≤ s+2), logX_eq _ hs] at hu
  linarith [normal_growth s hs,(lnZ_range s hs).2,(lnZ_range (s+2) (by linarith)).1]

lemma mem_to (t : ℝ) (i : Upper) : i ∈ heightsTo t ↔ ht i ≤ t := by
  simp [heightsTo,ht]

lemma exists_rank (rh : RiemannHypothesis) (k : ℕ) :
    ∃ i : Upper, Ranked k (ht i) := by
  let := infinite rh
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq Upper (k+1)
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image ht (Finset.card_pos.mp (by omega))
  have hle : k+1 ≤ (heightsTo (ht j)).card := by
    rw [← hs]
    exact Finset.card_le_card (fun i hi => (mem_to _ _).mpr (hmax i hi))
  let f := (heightsTo (ht j)).filter (fun i => k+1 ≤ (heightsTo (ht i)).card)
  have fj : j ∈ f := Finset.mem_filter.mpr ⟨(mem_to _ _).mpr le_rfl,hle⟩
  obtain ⟨i,hi,hmin⟩ := f.exists_min_image ht ⟨j,fj⟩
  have hic := (Finset.mem_filter.mp hi).2
  obtain ⟨b,hb,hc⟩ := Finset.exists_subset_card_eq hic
  refine ⟨i,zeros.upper i,?_,b,hc,fun p hp => (mem_to _ _).mp (hb hp)⟩
  let a := (heightsTo (ht i)).filter (fun p => ht p < ht i)
  refine ⟨a,?_,?_⟩
  · by_contra! hk
    obtain ⟨l,hl,hm⟩ := a.exists_max_image ht (Finset.card_pos.mp (by omega))
    have hl' := (Finset.mem_filter.mp hl).2
    have hsub : a ⊆ heightsTo (ht l) := fun p hp => (mem_to _ _).mpr (hm p hp)
    have hlj := (mem_to _ _).mp (Finset.mem_filter.mp hi).1
    exact (not_le.mpr hl') (hmin l (Finset.mem_filter.mpr
      ⟨(mem_to _ _).mpr (hl'.le.trans hlj),hk.trans_le (Finset.card_le_card hsub)⟩))
  · intro p hp
    exact le_of_not_gt fun h => hp (Finset.mem_filter.mpr ⟨(mem_to _ _).mpr h.le,h⟩)

lemma rank_of_index (i : Upper) : ∃ k, Ranked k (ht i) := by
  let a := (heightsTo (ht i)).filter (fun p => ht p < ht i)
  have hn : i ∉ a := by simp [a]
  refine ⟨a.card, zeros.upper i, ⟨a,le_rfl,?_⟩,insert i a,Finset.card_insert_of_notMem hn,?_⟩
  · intro p hp
    exact le_of_not_gt fun h => hp (Finset.mem_filter.mpr ⟨(mem_to _ _).mpr h.le,h⟩)
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact le_rfl
    · exact (Finset.mem_filter.mp hp).2.le
end Zohre.Recover
end
end PartAll

section PartStatement

/-! Input conversions and final reconstruction theorem. -/
open Real Filter
open scoped ComplexOrder Topology
noncomputable section
namespace Zohre.Recover

def left (r : ℕ) := 2*(r+1)*r
def mid (r : ℕ) := 2*(r+1)^2+1
def right (r : ℕ) := 2*(r+1)*(r+2)
def ind (r : ℕ) := 2*(r+1)^2
def family (r : ℕ) := wr (left r) (mid r)
def fromZero (rc data : ℕ → ℝ) (r : ℕ) := (log (data r)-log (rc r))/2

lemma first_row (r : ℕ) :
    Families.Progression (left r) (mid r) (right r) (ind r) ∧
    Families.First (left r) (mid r) (right r) (ind r) := by
  unfold left mid right ind
  push_cast
  constructor
  · simpa only [add_sub_cancel_right,add_assoc,one_add_one_eq_two] using
      Families.first_progression ((r:ℤ)+1) (by omega)
  · exact ⟨(r:ℤ)+1, by omega, by ring, rfl, by ring, rfl⟩

def Calibrated (rc : ℕ → ℝ) := ∀ r, pr (ind r)^2 * family r = rc r

lemma rational_constants : ∃ r : ℕ → ℚ, (∀ i, 0 < r i) ∧ Calibrated (fun i => r i) := by
  have h (i : ℕ) := rational_family (first_row i).1 2 (Or.inl ⟨rfl,(first_row i).2⟩)
  choose r hr hr' using h
  exact ⟨r,hr,hr'⟩

lemma input_equiv (rc : ℕ → ℝ) (h : Calibrated rc) : fromZero rc family = sample := by
  funext i
  have hn : 2 ≤ ind i := by unfold ind; nlinarith [Nat.zero_le i]
  have hp : pr (ind i) ≠ 0 := by
    intro e; exact (ppos _ hn).ne' (by rw [← pr_eq _ hn,e]; simp)
  have hw : family i ≠ 0 := by
    intro e
    exact (wpos (left i) (mid i) (right i)).ne' (by
      unfold family at e; rw [← wr_eq (first_row i).1,e]; simp)
  rw [fromZero,← h i, log_mul (pow_ne_zero 2 hp) hw,log_pow]
  change _ = -log (pr (ind i))
  norm_num; ring

def Result (p : ℕ → ℝ) : Prop :=
  (∀ k, ∃ i : Upper, Ranked k (ht i)) ∧
  (∀ i : Upper, ∃ k, Ranked k (ht i)) ∧
  (∀ (k : ℕ) (t : ℝ), Ranked k t →
      Tendsto (recover p k) atTop (𝓝 t) ∧
      ∀ M : ℕ, 1 ≤ M → ∀ v : ℕ → ℝ,
        (∀ j, j ≤ M^2 → |v j - scan p k M j| ≤ 1/8) →
        (t+1 ≤ M → (passes k M v).Nonempty) ∧
        ((passes k M v).Nonempty → |decode k M v - t| ≤ 2 / (M:ℝ))) ∧
  (∀ i : Upper, rho i = (1:ℂ)/2 + (ht i:ℂ)*Complex.I) ∧
  (∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n+1)) → s ≠ 1 →
    ∃ i : Upper, s = rho i ∨ s = 1 - rho i)

theorem result (rh : RiemannHypothesis) : Result sample := by
  refine ⟨exists_rank rh, rank_of_index, ?_, ?_, zeros.covers⟩
  · intro k t ht'
    refine ⟨convergence rh ht', ?_⟩
    intro M hm v hv
    exact ⟨complete rh ht' hm hv,certify rh ht' hm hv⟩
  · intro i
    have h : 1/2 - (rho i).re = 0 := (allCritical zeros).mpr rh i
    apply Complex.ext <;> norm_num [ht,Complex.mul_re,Complex.mul_im] ; linarith

def Claim : Prop := Result sample ∧
  (∃ r : ℕ → ℚ, (∀ i, 0 < r i) ∧ Calibrated (fun i => r i)) ∧
  (∀ rc, Calibrated rc → Result (fromZero rc family))

theorem conclude (rh : RiemannHypothesis) : Claim := by
  refine ⟨result rh,rational_constants,?_⟩
  intro rc h
  rw [input_equiv rc h]
  exact result rh
end Zohre.Recover
end
end PartStatement

section PartFinite

/-! Explicit conversion to finite prime data and a finite error budget. -/
open Real Filter
open scoped Topology ComplexOrder
noncomputable section
namespace Zohre.Recover

def datum (r : ℕ) (p : Nat.Primes) := -log (primeTerm (ind r) p)
def finiteSample (N r : ℕ) := ∑ p ∈ primesTo N, datum r p

lemma term_bounds (r : ℕ) (p : Nat.Primes) :
    1/2 ≤ primeTerm (ind r) p ∧ primeTerm (ind r) p ≤ 1 ∧ pf p ≤ primeTerm (ind r) p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have hq : 0 < (p:ℝ) := by linarith
  have hn : 2 ≤ ind r := by unfold ind; nlinarith [Nat.zero_le r]
  have hg : (p:ℝ)^2 + p + 1 ≤ ∑ i ∈ Finset.range (ind r+1), (p:ℝ)^i := by
    refine le_trans (b:= ∑ i ∈ Finset.range (2+1), (p:ℝ)^i) ?_ ?_
    · simp [Finset.sum_range_succ]; linarith
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => by positivity)
  have hh : primeFactor p ≤ primeTerm (ind r) p :=
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hg) _
  have hs : 1/2 ≤ primeFactor p := by
    rw [primeFactor,le_sub_comm]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by nlinarith :
      2 ≤ (p:ℝ)^2+p+1)).trans (by norm_num)
  exact ⟨hs.trans hh,sub_le_self _ (by positivity),
    (show (primeFactor p)^2 ≤ primeFactor p by nlinarith [(p_bounds p).2]).trans hh⟩

lemma datum_bounds (r : ℕ) (p : Nat.Primes) : 0 ≤ datum r p ∧ datum r p ≤ 2*(1-pf p) := by
  obtain ⟨lo,hi,hp⟩ := term_bounds r p
  have ht : 0 < primeTerm (ind r) p := by linarith
  have hu : (primeTerm (ind r) p)⁻¹ ≤ 2*(1-primeTerm (ind r) p)+1 := by
    rw [← one_div,div_le_iff₀ ht]; nlinarith
  unfold datum
  constructor
  · exact neg_nonneg.mpr (log_nonpos ht.le hi)
  · linarith [one_sub_inv_le_log_of_pos ht]

lemma datum_sum (r : ℕ) : HasSum (datum r) (sample r) := by
  have hn : 2 ≤ ind r := by unfold ind; nlinarith [Nat.zero_le r]
  have h := (prime_eval _ hn).log (norm_ne_zero_iff.mpr (ppos _ hn).ne')
  change HasSum _ (-log (pr (ind r)))
  rw [pr,(prime_eval _ hn).tprod_eq]
  apply h.neg.congr'
  filter_upwards with s
  simp only [datum,Finset.sum_neg_distrib]
  rw [Real.log_prod (fun p _ => (show 0 < primeTerm (ind r) p by linarith [(term_bounds r p).1]).ne')]

theorem prime_error (N : ℕ) (hN : 0 < N) (r : ℕ) :
    |finiteSample N r - sample r| ≤ 4 / (N:ℝ) := by
  classical
  rw [abs_sub_comm]
  apply le_of_tendsto ((Tendsto.sub_const (datum_sum r) (finiteSample N r)).abs)
  filter_upwards [eventually_ge_atTop (primesTo N)] with s hs
  rw [finiteSample, ← Finset.sum_sdiff hs,add_sub_cancel_right,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => (datum_bounds r i).1)]
  refine (Finset.sum_le_sum (fun i _ => (datum_bounds r i).2)).trans ?_
  rw [← Finset.mul_sum,show (4:ℝ)/(N:ℝ) = 2*(2/(N:ℝ)) by ring]
  apply mul_le_mul_of_nonneg_left (prime_tail N hN _ ?_) (by norm_num)
  intro p hp
  have h := (Finset.mem_sdiff.mp hp).2
  simp [primesTo] at h
  exact h.le

def Ready (k M : ℕ) (cut : ℕ → ℕ) (v : ℕ → ℝ) :=
  ∀ j, j ≤ M^2 → 0 < cut j ∧ 64*(readout k M j).cost ≤ (cut j:ℝ) ∧
    |v j - scan (finiteSample (cut j)) k M j| ≤ 1/16

lemma ready_accurate {k M : ℕ} {c : ℕ → ℕ} {v : ℕ → ℝ}
    (h : Ready k M c v) : Accurate k M v := by
  intro j hj
  obtain ⟨hc,hl,hr⟩ := h j hj
  have hp : (0:ℝ) < c j := by exact_mod_cast hc
  have hq : |scan (finiteSample (c j)) k M j - scan sample k M j| ≤ 1/16 := by
    refine ((readout k M j).stable _ _ _ (by positivity) (prime_error (c j) hc)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  rw [abs_le] at *
  constructor <;> linarith

/-- A successful finite scan is a certificate, including when the real
arithmetic is rounded within the indicated absolute tolerance. -/
def FiniteResult : Prop :=
  ∀ k t, Ranked k t → ∀ M : ℕ, 1 ≤ M → ∀ c v, Ready k M c v →
    (t+1 ≤ M → (passes k M v).Nonempty) ∧
    ((passes k M v).Nonempty → |decode k M v - t| ≤ 2 / (M:ℝ))

theorem finite_result (rh : RiemannHypothesis) : FiniteResult := by
  intro k t h M hm c v hv
  exact ⟨complete rh h hm (ready_accurate hv),certify rh h hm (ready_accurate hv)⟩
end Zohre.Recover
end
end PartFinite

section PartFinal

/-! The second interface uses just the zero products W of the first
family. Its auxiliary special values are explicit even Bernoulli values. -/
open Real Filter
open scoped Topology ComplexOrder
noncomputable section
namespace Zohre.Recover

def evenLog (s : ℕ) : ℝ :=
  log ‖(-1:ℂ)^(s/2+1)*2^(s-1)*(π:ℂ)^s*(bernoulli s:ℂ)/(Nat.factorial s:ℂ)‖
def evenX (s : ℕ) : ℝ := if s = 0 then 0 else normal s + evenLog s

lemma evenLog_correct (s : ℕ) (hs : 2 ≤ s) (he : s%2 = 0) :
    evenLog s = lnZ s := by
  have h := zpos s hs
  obtain ⟨k,rfl⟩ : ∃ k, s=2*k := ⟨s/2,by omega⟩
  rw [lnZ,Complex.ofReal_natCast,← norm_re h, Nat.cast_mul,Nat.cast_ofNat,
    riemannZeta_two_mul_nat (by omega : k ≠ 0),evenLog,show 2*k/2=k by omega]

lemma evenX_correct (s : ℕ) (hs : s=0 ∨ 3 ≤ s) (he : s%2=0) :
    evenX s = logX s := by
  rcases hs with h|h
  · simp [h,evenX,logX]
  rw [evenX,ite_eq_right (by omega : s ≠ 0),logX_eq s (by exact_mod_cast h),
    evenLog_correct s (by omega) he]

def familyInput (data : ℕ → ℝ) (r : ℕ) :=
  (log (data r) - evenX (left r) - evenX (right r))/2 +
    normal (mid r) + evenLog (ind r)

lemma family_input : familyInput family = sample := by
  funext i
  have hn : 2 ≤ ind i := by unfold ind; nlinarith [Nat.zero_le i]
  have hl : left i = 0 ∨ 3 ≤ left i := by
    unfold left; by_cases h : i = 0
    · simp [h]
    · right; nlinarith [show 1 ≤ i by omega]
  have hj : 3 ≤ right i := by unfold right; nlinarith [Nat.zero_le i]
  have hm : 3 ≤ (mid i:ℝ) := by
    exact_mod_cast (show 3 ≤ mid i from Nat.succ_le_succ hn)
  have eq : log (family i) = logX (left i) + logX (right i) - 2*logX (mid i) := by
    have h0 (s : ℕ) := norm_ne_zero_iff.mpr (X_pos s).ne'
    unfold family wr
    rw [(zero_eval _ _ _ _ (first_row i).1).tprod_eq,wval,norm_div,norm_mul,norm_pow,
      log_div (mul_ne_zero (h0 _) (h0 _)) (pow_ne_zero 2 (h0 _)),
      log_mul (h0 _) (h0 _),log_pow]
    simp [logX]
  have hs : sample i = lnZ (ind i) - lnZ (mid i) := by
    have h1 := Complex.pos_iff.mp (zpos _ hn)
    have h2 := Complex.pos_iff.mp (zpos (ind i + 1) (by omega))
    have hp' := congrArg norm (pr_eq _ hn)
    have hp : 0 < pr (ind i) := Complex.zero_lt_real.mp ((pr_eq _ hn).symm ▸ ppos _ hn)
    rw [Complex.norm_of_nonneg hp.le,pval,← Nat.cast_succ,norm_div,
      norm_re (zpos _ hn),norm_re (zpos (ind i+1) (by omega))] at hp'
    change -log (pr (ind i)) = _
    rw [hp', log_div h2.1.ne' h1.1.ne', neg_sub]
    simp only [lnZ,Complex.ofReal_natCast]; rfl
  rw [familyInput,eq,evenX_correct _ hl (by simp [left,Nat.mul_mod]),
    evenX_correct _ (Or.inr hj) (by simp [right,Nat.mul_mod]),
    evenLog_correct _ hn (by simp [ind]),logX_eq _ hm,hs]
  ring

lemma unique_rank {k : ℕ} {t v : ℝ} (r : Ranked k t) (s : Ranked k v) : t = v := by
  have h {a b : ℝ} (ha : Ranked k a) (hb : Ranked k b) : a ≤ b := by
    obtain ⟨A,hA,la⟩ := ha.below
    obtain ⟨B,hB,lb⟩ := hb.through
    by_contra! hh
    have hs : B ⊆ A := by
      intro i hi
      by_contra he
      exact (not_le.mpr hh) ((la i he).trans (lb i hi))
    have := Finset.card_le_card hs
    omega
  exact le_antisymm (h r s) (h s r)

def cutoff (k M j : ℕ) : ℕ := ⌈64*(readout k M j).cost⌉₊ + 1
def finiteValues (k M j : ℕ) := scan (finiteSample (cutoff k M j)) k M j
def finiteHeight (k M : ℕ) := decode k M (finiteValues k M)

lemma default_ready (k M : ℕ) : Ready k M (cutoff k M) (finiteValues k M) := by
  intro j _
  refine ⟨Nat.succ_pos _,?_,by unfold finiteValues; simp⟩
  rw [cutoff,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

def ArbitraryPrecision : Prop :=
  ∀ k, ∃! t : ℝ, Ranked k t ∧
    Tendsto (finiteHeight k) atTop (𝓝 t) ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ M : ℕ in atTop,
      (passes k M (finiteValues k M)).Nonempty ∧
      |finiteHeight k M - t| ≤ 2 / (M:ℝ) ∧ 2 / (M:ℝ) < e

theorem arbitrary (rh : RiemannHypothesis) : ArbitraryPrecision := by
  intro k
  obtain ⟨i,hi⟩ := exists_rank rh k
  have he (e : ℝ) (he : 0 < e) : ∀ᶠ M : ℕ in atTop,
      (passes k M (finiteValues k M)).Nonempty ∧
      |finiteHeight k M - ht i| ≤ 2 / (M:ℝ) ∧ 2 / (M:ℝ) < e := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (ht i+1)), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop (2/e))] with M hm ht hb
    have hv := ready_accurate (default_ready k M)
    have hn := complete rh hi hm hv ht
    exact ⟨hn,certify rh hi hm hv hn,(div_lt_comm₀ (by exact_mod_cast hm) he).mpr hb⟩
  refine ⟨ht i,⟨hi,?_,he⟩,fun _ h => unique_rank h.1 hi⟩
  apply Metric.tendsto_nhds.mpr
  intro e hp
  filter_upwards [he e hp] with M hm
  rw [Real.dist_eq]; exact hm.2.1.trans_lt hm.2.2

def Reconstruction : Prop :=
  Claim ∧ Result (familyInput family) ∧ FiniteResult ∧ ArbitraryPrecision ∧
  (∀ N : ℕ, 0 < N → ∀ r, |finiteSample N r - sample r| ≤ 4/(N:ℝ))

theorem finish (rh : RiemannHypothesis) : Reconstruction := by
  refine ⟨conclude rh,?_,finite_result rh,arbitrary rh,prime_error⟩
  rw [family_input]
  exact result rh
end Zohre.Recover
end
end PartFinal

#print Zohre.Recover.Reconstruction
#print Zohre.Recover.Result
#print Zohre.Recover.FiniteResult
#print Zohre.Recover.ArbitraryPrecision
#print axioms Zohre.Recover.finish
