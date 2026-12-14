import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Robust diagonal bound: arithmetic induction and digit selection

The finite certificates below isolate the needed matrix estimate and the
entropy and linear-algebra input from the bookkeeping in the proof. A
certificate is an explicit hypothesis, never an axiom.
-/

namespace Discovery.Contraction
open Finset

def planes (q : ℕ) := 1 + q / 4

def shift (j : ℕ) := if j = 0 then 0 else 2 * j + 1

theorem precision {q j : ℕ} (hq : 0 < q) (hj : j < planes q) :
    shift j < q ∧ q ≤ 4 * (q - shift j) := by
  unfold planes at hj
  unfold shift
  split <;> omega

/-- One coordinate of the difference of two base-four words. The signed
digits are in {-1,0,1}. Digits above j agree in the coupled experiment. -/
def word (d : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range j, 4^i * d i

theorem tail_bound (d : ℕ → ℤ) (hd : ∀ i, |d i| ≤ 1) (j : ℕ) :
    3 * |word d j| ≤ (4:ℤ)^j - 1 := by
  induction j with
  | zero => simp [word]
  | succ j ih =>
    have hm : |(4:ℤ)^j * d j| ≤ (4:ℤ)^j := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 4^j)]
      exact mul_le_of_le_one_right (by positivity) (hd j)
    rw [show word d (j+1) = word d j + 4^j * d j by simp [word, sum_range_succ]]
    rw [pow_succ]
    linarith [abs_add_le (word d j) ((4:ℤ)^j * d j)]

/-- Clearing the dyadic denominator gives the two bounds 1 and 1/3. -/
theorem digit_separation (d : ℕ → ℤ) (hd : ∀ i, |d i| ≤ 1) (j : ℕ) :
    |word d (j+1)| ≤ (2:ℤ)^(shift j) ∧
    (d j ≠ 0 → (2:ℤ)^(shift j) ≤ 3 * |word d (j+1)|) := by
  by_cases hj : j = 0
  · subst j
    simp [word, shift]
    have h := hd 0
    have hpos : d 0 ≠ 0 → 0 < |d 0| := abs_pos.mpr
    omega
  have hs : (2:ℤ)^(shift j) = 4^j * 2 := by
    simp [shift, hj, pow_succ, pow_mul, show (2:ℤ)^2 = 4 by norm_num]
  rw [hs]
  constructor
  · have h := tail_bound d hd (j+1)
    rw [pow_succ] at h
    linarith [show (0:ℤ) ≤ 4^j by positivity]
  intro hdj
  have hh : |d j| = 1 := by
    have := hd j
    have := abs_pos.mpr hdj
    omega
  have ha : |(4:ℤ)^j * d j| = (4:ℤ)^j := by
    rw [abs_mul, hh, mul_one, abs_of_nonneg (by positivity)]
  have ht := abs_sub (word d (j+1)) (word d j)
  rw [show word d (j+1) - word d j = 4^j * d j by simp [word, sum_range_succ], ha] at ht
  linarith [tail_bound d hd j]

/-- If the rational rank is too small, the mean information loss forces
at least one conditional plane with loss strictly smaller than N/16. -/
theorem low_loss {k N b q r : ℕ} (hk : 2 ≤ k)
    (hr : 64^k * (b+q) * r < q*N)
    (loss : Fin (planes q) → ℝ)
    (chain : (∑ j, loss j) ≤ ((b:ℝ) + q) * r) :
    ∃ j, loss j < (N:ℝ)/16 := by
  have hm : 64 * (b+q) * r < 4 * planes q * N := by
    have h1 : 64 ≤ (64:ℕ)^k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 64) (show 1 ≤ k by omega))
    have h2 : q ≤ 4 * planes q := by unfold planes; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right r (Nat.mul_le_mul_right (b+q) h1))
      (lt_of_lt_of_le hr (Nat.mul_le_mul_right N h2))
  have hm' : 64 * ((b:ℝ)+q) * r < 4 * (planes q:ℝ) * N := by exact_mod_cast hm
  by_contra! h
  have hl : (∑ _j : Fin (planes q), (N:ℝ)/16) ≤ ∑ j, loss j :=
    sum_le_sum fun j _ => h j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  have hn : 0 ≤ (planes q:ℝ) * N := by positivity
  linarith

/-- A finite conditional resampling experiment. Energy is the squared
contraction error divided by the initial squared Frobenius norm, taken
to be zero when that norm vanishes. -/
structure Pair (N j : ℕ) where
  size : ℕ
  prob : Fin size → ℝ
  nonneg : ∀ w, 0 ≤ prob w
  total : ∑ w, prob w = 1
  digit : Fin size → Fin N → ℕ → ℤ
  binary : ∀ w i n, |digit w i n| ≤ 1
  bias : Fin size → Fin N → ℝ
  energy : Fin size → ℝ
  energy_nonneg : ∀ w, 0 ≤ energy w
  energy_bound : ∑ w, prob w * energy w ≤ 2

def good {N j : ℕ} (T : Pair N j) (w : Fin T.size) : Finset (Fin N) :=
  univ.filter (fun i => T.digit w i j ≠ 0)

def mismatch {N j : ℕ} (T : Pair N j) (w : Fin T.size) : ℕ :=
  (good T w).card

def disagreement (p : ℝ) := 2*p*(1-p)

noncomputable def deficit (p : ℝ) := 2*(p-1/2)^2

theorem disagreement_identity (p : ℝ) : disagreement p + deficit p = 1/2 := by
  unfold disagreement deficit
  ring

def avgMismatch {N j : ℕ} (T : Pair N j) :=
  ∑ w, T.prob w * (mismatch T w : ℝ)

def coupled {N j : ℕ} (T : Pair N j) : Prop :=
  avgMismatch T = ∑ w, T.prob w * ∑ i, disagreement (T.bias w i)

noncomputable def biasLoss {N j : ℕ} (T : Pair N j) :=
  ∑ w, T.prob w * ∑ i, deficit (T.bias w i)

theorem mismatch_mean {N j : ℕ} (T : Pair N j) (hc : coupled T)
    (h : biasLoss T < (N:ℝ)/16) : 7 * (N:ℝ) / 16 < avgMismatch T := by
  have he : avgMismatch T + biasLoss T = (N:ℝ)/2 := by
    rw [show avgMismatch T = _ from hc]
    unfold biasLoss
    rw [← sum_add_distrib]
    have hs (w : Fin T.size) :
        (∑ i, disagreement (T.bias w i)) + (∑ i, deficit (T.bias w i)) = (N:ℝ)/2 := by
      rw [← sum_add_distrib]
      simp [disagreement_identity, nsmul_eq_mul]
      ring
    simp_rw [← mul_add, hs]
    rw [← sum_mul, T.total, one_mul]
  linarith

/-- A direct weighted inequality combines the two selection events. -/
theorem choose_pair {N j : ℕ} (T : Pair N j) (hc : coupled T)
    (h : biasLoss T < (N:ℝ)/16) :
    ∃ w, N ≤ 4 * mismatch T w ∧ T.energy w ≤ 16 := by
  have hm := mismatch_mean T hc h
  by_contra! hn
  have hp (w : Fin T.size) :
      (mismatch T w:ℝ) ≤ (N:ℝ)/4 + (N:ℝ) * T.energy w / 16 := by
    by_cases hw : N ≤ 4 * mismatch T w
    · have h1 : mismatch T w ≤ N := by
        simpa using (card_le_univ (good T w))
      have h2 : (mismatch T w:ℝ) ≤ N := by exact_mod_cast h1
      nlinarith [hn w hw, show (0:ℝ) ≤ N by positivity]
    · have h1 : (4:ℝ) * (mismatch T w:ℝ) < N := by exact_mod_cast (lt_of_not_ge hw)
      linarith [mul_nonneg (show (0:ℝ) ≤ N by positivity) (T.energy_nonneg w)]
  have hs : avgMismatch T ≤ ∑ w, (T.prob w * ((N:ℝ)/4) +
                                   (T.prob w * T.energy w) * ((N:ℝ)/16)) := by
    refine sum_le_sum ?_
    intro w _
    apply le_of_le_of_eq (mul_le_mul_of_nonneg_left (hp w) (T.nonneg w))
    ring
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, T.total] at hs
  have hu := mul_le_mul_of_nonneg_right T.energy_bound (show (0:ℝ) ≤ (N:ℝ)/16 by positivity)
  linarith [show (0:ℝ) ≤ N by positivity]

/-! ### A binary information estimate without a differentiability hypothesis
Use a finite telescope of tangent inequalities for x log x. -/

private noncomputable def xlog (x : ℝ) := x * Real.log x

private noncomputable def symLog (t : ℝ) := xlog (1+t) + xlog (1-t)

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    xlog y + (x-y)*(1+Real.log y) ≤ xlog x := by
  unfold xlog
  rcases eq_or_lt_of_le hx with hx|hx
  · rw [← hx]
    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at h'
  linarith

private theorem log_gap {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    3*t/2 ≤ Real.log (1+t) - Real.log (1-t) := by
  have hp : 0 < 1+t := by linarith
  have hn : 0 < 1-t := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hp
  have ha : t/2 ≤ 1 - (1+t)⁻¹ := by
    apply le_of_mul_le_mul_right _ hp
    rw [sub_mul, inv_mul_cancel₀ hp.ne']
    nlinarith
  linarith [Real.log_le_sub_one_of_pos hn]

private theorem sym_step {x d : ℝ} (hx : 0 ≤ x) (h1 : x < 1)
    (hd : 0 ≤ d) (he : x+d ≤ 1) :
    symLog x + 3*x*d/2 ≤ symLog (x+d) := by
  have hsum := tangent (by linarith : 0 ≤ 1+(x+d)) (by linarith : 0 < 1+x)
  have hdiff := tangent (by linarith : 0 ≤ 1-(x+d)) (by linarith : 0 < 1-x)
  unfold symLog
  linarith [mul_le_mul_of_nonneg_right (log_gap hx h1) hd]

private theorem sym_estimate {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    Real.log 2 * t^2 ≤ symLog t := by
  have hchain (n : ℕ) (hn : n ≤ 32) :
      3/4 * (n:ℝ) * ((n:ℝ)-1) * (t/32)^2 ≤ symLog (n*(t/32)) := by
    induction n with
    | zero => simp [symLog, xlog]
    | succ n ih =>
      have hnat : (n:ℝ) ≤ 31 := by exact_mod_cast (show n ≤ 31 by omega)
      have hpos : (0:ℝ) ≤ n := by positivity
      have hm := mul_le_mul_of_nonneg_left h1 hpos
      have hs := sym_step (x := n*(t/32)) (d := t/32) (by positivity)
        (by linarith) (by positivity) (by linarith)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [ih (by omega)]
  have hl := Real.log_le_log (show (0:ℝ)<2 by norm_num)
    (show (2:ℝ) ≤ (209/200:ℝ)^16 by norm_num)
  rw [Real.log_pow] at hl
  have hl' := Real.log_le_sub_one_of_pos (show (0:ℝ) < 209/200 by norm_num)
  have hl2 : Real.log 2 ≤ 72/100 := by norm_num at hl; linarith
  have hh := hchain 32 (by decide)
  norm_num at hh
  rw [show 32*(t/32) = t by ring] at hh
  linarith [mul_le_mul_of_nonneg_right hl2 (sq_nonneg t), sq_nonneg t]

/-- The binary relative entropy to the fair coin, in bits. -/
noncomputable def coinLoss (p : ℝ) :=
  symLog (2*p-1) / (2*Real.log 2)

theorem binary_entropy_bound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    deficit p ≤ coinLoss p := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold coinLoss deficit
  rw [le_div_iff₀ (by positivity : 0 < 2*Real.log 2)]
  by_cases h : 0 ≤ 2*p-1
  · linarith [sym_estimate h (by linarith)]
  have he : symLog (2*p-1) = symLog (-(2*p-1)) := by
    simp only [symLog, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  rw [he]
  linarith [sym_estimate (show 0 ≤ -(2*p-1) by linarith) (by linarith)]


/-- The residue condition is on the integral matrix, and no division
in a finite ring is used. -/
theorem kernel_lift {n s : ℕ}
    (A : (Fin n → ℤ) →ₗ[ℤ] (Fin s → ℤ)) (ha : Function.Surjective A)
    (d : Fin n → ℤ) (m : ℤ) (hd : ∀ i, m ∣ A d i) :
    ∃ w v : Fin n → ℤ, A w = 0 ∧ d = w + m • v := by
  choose t ht using hd
  obtain ⟨v, hv⟩ := ha t
  refine ⟨d - m • v, v, ?_, (sub_add_cancel _ _).symm⟩
  rw [map_sub, map_smul, hv, sub_eq_zero]
  funext i
  exact ht i

/-- Clear the new denominator 2^(b+l). Here Z denotes the integral
map 2^b Z_original, and G denotes G_original divided by 2^q. -/
theorem modular_transfer {n s b q l : ℕ} (hl : l ≤ q)
    (A : (Fin n → ℤ) →ₗ[ℤ] (Fin s → ℤ)) (ha : Function.Surjective A)
    (d : Fin n → ℤ) (hd : ∀ i, (2:ℤ)^(b+q) ∣ A d i) :
    ∃ w : Fin n → ℤ, A w = 0 ∧
      ∀ Z G : (Fin n → ℤ) →ₗ[ℤ] ℤ, ∃ c : ℤ,
        Z d + 2^(b+q) * G d = Z w + 2^(b+l) * 2^(q-l) * c := by
  obtain ⟨w,v,hw,hv⟩ := kernel_lift A ha d _ hd
  refine ⟨w, hw, fun Z G => ⟨Z v + G d, ?_⟩⟩
  have hz : Z d = Z w + 2^(b+q) * Z v := by
    rw [hv, map_add, map_smul, smul_eq_mul]
  rw [hz, ← pow_add, show b+l+(q-l) = b+q by omega]
  ring

/-- The numerical last step in the matrix argument. The minor estimate
is given in its logarithmic form after clearing factors of two. -/
theorem matrix_bound {N s b q r : ℕ} (hq : 0 < q)
    (hs : (100^4-1)*N ≤ 100^4*s)
    (minor : r ≤ s → 2*q*s ≤ s+2*(b+q)*r) :
    q*N ≤ 64^2*(b+q)*r := by
  have h1 : N ≤ 2*s := by omega
  have h2 : q*s ≤ 2*(b+q)*r := by
    rcases le_or_gt r s with h|h
    · have ht := Nat.mul_le_mul_right s (show 1 ≤ q by omega)
      linarith [minor h]
    · have ht := Nat.mul_le_mul (show q ≤ b+q by omega) h.le
      linarith [Nat.zero_le ((b+q)*r)]
  have ht := Nat.mul_le_mul_left q h1
  linarith [Nat.zero_le ((b+q)*r)]

/-- Normalized squared energy after contracting and restricting. -/
theorem energy_rescale {k N N' : ℕ} (hN : N ≤ 4*N') {a v : ℝ}
    (h : v ≤ 16 * (a/100^(k+1))^2 * N) :
    v ≤ ((a/3)/100^k)^2 * N' := by
  have hn : (N:ℝ) ≤ 4*N' := by exact_mod_cast hN
  have h0 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 16 * (a/100^(k+1))^2)
  refine le_trans (le_trans h h0) ?_
  rw [pow_succ]
  have he : (0:ℝ) ≤ (a/100^k)^2 * N' := by positivity
  ring_nf at he ⊢
  linarith

/-- The tensor-specific interface: probabilistic identities for the
resampling, and the algebraic contraction at a chosen good outcome.
The size bound on the surviving set is needed by energy_rescale. -/
structure Step (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (k N b q r : ℕ) where
  loss : Fin (planes q) → ℝ
  chain : (∑ j, loss j) ≤ ((b:ℝ)+q) * r
  trials : ∀ j : Fin (planes q), Pair N j.val
  pairing : ∀ j, coupled (trials j)
  bias_prob : ∀ j w i, 0 ≤ (trials j).bias w i ∧ (trials j).bias w i ≤ 1
  loss_bound : ∀ j, (∑ w, (trials j).prob w *
    ∑ i, coinLoss ((trials j).bias w i)) ≤ loss j
  restrict : ∀ (j : Fin (planes q)) (w : Fin (trials j).size),
    N ≤ 4 * mismatch (trials j) w →
    (trials j).energy w ≤ 16 →
    (∀ i, |word ((trials j).digit w i) (j.val+1)| ≤ (2:ℤ)^shift j.val) →
    (∀ i ∈ good (trials j) w,
      (2:ℤ)^shift j.val ≤ 3 * |word ((trials j).digit w i) (j.val+1)|) →
    P k (mismatch (trials j) w) (b+shift j.val) (q-shift j.val) r

theorem rational_bound (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (matrix : ∀ N b q r, 0 < q → P 2 N b q r → q*N ≤ 64^2*(b+q)*r)
    (step : ∀ k N b q r, 2 ≤ k → 0 < q → P (k+1) N b q r →
      64^(k+1)*(b+q)*r < q*N → Nonempty (Step P k N b q r))
    {k N b q r : ℕ} (hk : 2 ≤ k) (hq : 0 < q) (hp : P k N b q r) :
    q*N ≤ 64^k*(b+q)*r := by
  induction k, hk using Nat.le_induction generalizing N b q with
  | base => exact matrix N b q r hq hp
  | succ k hk ih =>
    by_contra! hr
    obtain ⟨D⟩ := step k N b q r hk hq hp hr
    obtain ⟨j,hj⟩ := low_loss (by omega : 2 ≤ k+1) hr D.loss D.chain
    have hb : biasLoss (D.trials j) ≤ D.loss j := by
      refine le_trans ?_ (D.loss_bound j)
      unfold biasLoss
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ ((D.trials j).nonneg w)
      exact sum_le_sum fun i _ => binary_entropy_bound (D.bias_prob j w i).1 (D.bias_prob j w i).2
    obtain ⟨w,hN,he⟩ := choose_pair (D.trials j) (D.pairing j)
      (lt_of_le_of_lt hb hj)
    have hd (i : Fin N) := digit_separation _ ((D.trials j).binary w i) j.val
    have hp' := D.restrict j w hN he (fun i => (hd i).1)
      (fun i hi => (hd i).2 (mem_filter.mp hi).2)
    obtain ⟨hs,hq'⟩ := precision hq j.isLt
    have hl := ih (Nat.sub_pos_of_lt hs) hp'
    rw [show b + shift j.val + (q - shift j.val) = b+q by omega] at hl
    have H : q*N ≤ 16 * (64^k * (b+q)*r) := by
      calc
        _ ≤ (4 * (q-shift j.val)) * (4*mismatch (D.trials j) w) := Nat.mul_le_mul hq' hN
        _ = 16 * ((q-shift j.val) * mismatch (D.trials j) w) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 16 hl
    rw [pow_succ] at hr
    linarith [Nat.zero_le (64^k * (b+q)*r)]



/-- Conditional independent resampling is controlled by twice the mean
square around any common centre. Apply this coordinatewise before summing
over the entries of the contracted tensor. -/
theorem resampling_variance {n : ℕ} (p f : Fin n → ℝ)
    (mass : ∑ i, p i = 1) (c : ℝ) :
    (∑ i, p i * ∑ j, p j * (f i - f j)^2) ≤
      2 * ∑ i, p i * (f i - c)^2 := by
  let V := ∑ j, p j * (f j - c)^2
  let M := ∑ j, p j * (f j - c)
  have hi (i : Fin n) : (∑ j, p j * (f i - f j)^2) =
      (f i-c)^2 + V - (2 * (f i-c)) * M := by
    have h (j : Fin n) : p j * (f i - f j)^2 =
        p j * (f i - c)^2 + p j * (f j - c)^2 -
          (2 * (f i-c)) * (p j * (f j-c)) := by ring
    simp_rw [h]
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, mass, one_mul, ← mul_sum]
  have ho (i : Fin n) : p i * (∑ j, p j * (f i - f j)^2) =
      p i * (f i-c)^2 + p i * V - (2*M) * (p i * (f i-c)) := by
    rw [hi]
    ring
  simp_rw [ho]
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, mass, one_mul, ← mul_sum]
  change V + V - 2 * M * M ≤ 2 * V
  linarith [sq_nonneg M]

/-- Sum of the individual digit variances, after clearing factors of four. -/
theorem variance_budget (j : ℕ) :
    (∑ i ∈ range (j+1), (16:ℕ)^i) ≤ 4 * 2^(2*shift j) := by
  have hh : (∑ i ∈ range (j+1), 16^i) ≤ 2 * 16^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, pow_succ]
      omega
  by_cases hj : j = 0
  · simp [hj, shift]
  rw [show 2*shift j = 4*j + 2 by simp [shift,hj]; omega, pow_add, pow_mul]
  change _ ≤ 4 * (16^j * 4)
  omega

/-- Splitting the values of a linear functional on a field product costs
at most one term per basis element. No integrality of the factors is used. -/
theorem split_product {K : Type} [Field K] [Algebra ℚ K] {d : ℕ}
    (B : Module.Basis (Fin d) ℚ K) (L : K →ₗ[ℚ] ℚ) (f g : K) :
    L (f * g) = ∑ i, B.repr f i * L (B i * g) := by
  calc
    L (f*g) = L ((∑ i, B.repr f i • B i)*g) := by rw [B.sum_repr]
    _ = _ := by simp_rw [sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

/-- Applying the rational inequality to the direct sum at L interpolation
nodes, where the number field has degree d, gives the complex constant. -/
theorem complex_bound (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (matrix : ∀ N b q r, 0 < q → P 2 N b q r → q*N ≤ 64^2*(b+q)*r)
    (step : ∀ k N b q r, 2 ≤ k → 0 < q → P (k+1) N b q r →
      64^(k+1)*(b+q)*r < q*N → Nonempty (Step P k N b q r))
    {k N b q r : ℕ} (hk : 2 ≤ k) (hq : 0 < q)
    (descent : ∃ d L : ℕ, 0 < d ∧ d ≤ k*L ∧ P k (L*N) b q (d*r)) :
    q*N ≤ k * 64^k * (b+q) * r := by
  obtain ⟨d,L,hd,hl,hp⟩ := descent
  have hr := rational_bound P matrix step hk hq hp
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    d * (q * N) ≤ k * L * (q * N) := Nat.mul_le_mul_right _ hl
    _ = k * (q * (L * N)) := by ring
    _ ≤ k * (64^k * (b+q) * (d*r)) := Nat.mul_le_mul_left k hr
    _ = d * (k * 64^k * (b+q) * r) := by ring

end Discovery.Contraction
