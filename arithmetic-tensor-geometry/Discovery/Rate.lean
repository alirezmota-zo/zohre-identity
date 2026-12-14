import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Topology

/-!
# Passage to the network cost rate

All network-dependent bounds below are explicit hypotheses. This file proves
the limit from the finite bounds, including the square-root remainder, and
the disappearance of the denominator discount if either error vanishes.
All logarithms used for bit counts are binary.
-/

namespace Discovery.Rate
noncomputable section

def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

def discount (b q : ℕ) : ℝ := bits (1 + (b : ℝ) / q)

def normalized (f : ℕ → ℝ) (n : ℕ) : ℝ := f n / (n : ℝ)

/-- The square root allowance in the finite upper bound is sublinear. -/
theorem sqrt_sublinear (D : ℝ) :
    Tendsto (normalized (fun n => D * Real.sqrt ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ht := ((h.add (h.pow 2)).sqrt).const_mul D
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.sqrt_zero, mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (1 / (n : ℝ)) + (1 / (n : ℝ))^2 = ((n:ℝ)+1) / (n:ℝ)^2 := by
    field_simp
  change D * Real.sqrt (1 / (n : ℝ) + (1 / (n : ℝ)) ^ 2) =
    D * Real.sqrt ((n:ℝ) + 1) / (n:ℝ)
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le, mul_div_assoc]

/-- Taking the positive part commutes with the limiting operation here. -/
theorem cost_term_limit {X Y : ℕ → ℝ} {ρ σ : ℝ}
    (hx : Tendsto (normalized X) atTop (𝓝 ρ))
    (hy : Tendsto (normalized Y) atTop (𝓝 σ)) (τ K : ℝ) :
    Tendsto (normalized (fun n => τ * max ((n:ℝ) - X n - Y n - K) 0))
      atTop (𝓝 (τ * max (1 - ρ - σ) 0)) := by
  have ho : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hK : Tendsto (fun n : ℕ => K / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat K
  have hz : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have ht := (((((ho.sub hx).sub hy).sub hK).max hz).const_mul τ)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  change τ * max (1 - X n / n - Y n / n - K / n) 0 =
    τ * max ((n:ℝ) - X n - Y n - K) 0 / n
  rw [mul_div_assoc, ← max_div_div_right hpos.le, zero_div,
    sub_div, sub_div, sub_div, div_self hpos.ne']

/-- Exact rate conditional on the two explicitly stated finite network estimates. -/
theorem limit_of_finite_bounds {C X Y : ℕ → ℝ} {τ ρ σ K D : ℝ}
    (hx : Tendsto (normalized X) atTop (𝓝 ρ))
    (hy : Tendsto (normalized Y) atTop (𝓝 σ))
    (lo : ∀ᶠ n : ℕ in atTop, τ * max ((n:ℝ) - X n - Y n - K) 0 ≤ C n)
    (hi : ∀ᶠ n : ℕ in atTop, C n ≤
      τ * max ((n:ℝ) - X n - Y n) 0 + D * Real.sqrt ((n:ℝ) + 1)) :
    Tendsto (normalized C) atTop (𝓝 (τ * max (1 - ρ - σ) 0)) := by
  have lower := cost_term_limit hx hy τ K
  have upper := (cost_term_limit hx hy τ 0).add (sqrt_sublinear D)
  simp only [sub_zero, add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [lo] with n h
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
  · filter_upwards [hi] with n h
    simpa only [normalized, add_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

/-- The two logarithmic budgets and the lower-order correction from the cut inequality. -/
theorem network_rate {C : ℕ → ℝ} {M b q : ℕ → ℕ} {τ ρ σ D : ℝ} (k : ℕ)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (hq : Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 σ))
    (lo : ∀ᶠ n : ℕ in atTop, τ * max ((n:ℝ) - bits (M n) - discount (b n) (q n) -
      (6 * (k:ℝ) + bits k)) 0 ≤ C n)
    (hi : ∀ᶠ n : ℕ in atTop, C n ≤ τ * max ((n:ℝ) - bits (M n) - discount (b n) (q n)) 0
      + D * Real.sqrt ((n:ℝ) + 1)) :
    Tendsto (normalized C) atTop (𝓝 (τ * max (1 - ρ - σ) 0)) :=
  limit_of_finite_bounds hm hq lo hi

/-- The modulus exponent r = b + 1 already limits the saving to one bit. -/
theorem discount_succ (b : ℕ) : discount b (b + 1) ≤ 1 := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  rw [one_mul]
  apply Real.log_le_log (by positivity)
  push_cast
  have h : (b:ℝ) / (b + 1 : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  linarith

/-- If the small error is absent, integrality permits the b=0 lower bound.
If the divisible error is absent, the lower bound holds for every r>0.
These are the two alternatives in the hypothesis, allowed to alternate with n. -/
theorem one_error_rate {C : ℕ → ℝ} {M b q : ℕ → ℕ} {τ ρ K D : ℝ}
    (hτ : 0 ≤ τ)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (lo : ∀ᶠ n : ℕ in atTop,
      (τ * max ((n:ℝ) - bits (M n) - discount 0 (q n) - K) 0 ≤ C n) ∨
      (∀ r : ℕ, 0 < r →
        τ * max ((n:ℝ) - bits (M n) - discount (b n) r - K) 0 ≤ C n))
    (hi : ∀ᶠ n : ℕ in atTop, C n ≤ τ * max ((n:ℝ) - bits (M n)) 0
      + D * Real.sqrt ((n:ℝ) + 1)) :
    Tendsto (normalized C) atTop (𝓝 (τ * max (1 - ρ) 0)) := by
  have hy : Tendsto (normalized fun _ => (0:ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_div_atTop_nhds_zero_nat (0:ℝ)
  suffices Tendsto (normalized C) atTop (𝓝 (τ * max (1 - ρ - 0) 0)) by simpa using this
  apply limit_of_finite_bounds (K := K + 1) (D := D) hm hy
  · filter_upwards [lo] with n h
    obtain ⟨δ, hδ, hC⟩ : ∃ δ : ℝ, δ ≤ 1 ∧
        τ * max ((n:ℝ) - bits (M n) - δ - K) 0 ≤ C n := by
      rcases h with h | h
      · exact ⟨discount 0 (q n), by simp [discount, bits], h⟩
      · exact ⟨_, discount_succ (b n), h _ (Nat.succ_pos _)⟩
    exact le_trans (mul_le_mul_of_nonneg_left
      (max_le_max (by linarith) (le_refl _)) hτ) hC
  · simpa only [sub_zero] using hi

/-- Each ceiling in the block construction costs at most one additional bit. -/
theorem ceil_bits {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits ⌈x / y⌉₊ ≤ max (bits x - bits y) 0 + 1 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hxy := div_pos hx hy
  have hp : (0:ℝ) < ⌈x / y⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hxy
  have h := Nat.ceil_lt_add_one hxy.le
  rcases le_total (x/y) 1 with hxy' | hxy'
  · have hu : bits ⌈x / y⌉₊ ≤ 1 := by
      apply (div_le_iff₀ h2).mpr
      rw [one_mul]
      exact Real.log_le_log hp (by linarith)
    exact hu.trans (by linarith [le_max_right (bits x - bits y) (0:ℝ)])
  · have hu : bits ⌈x / y⌉₊ ≤ bits x - bits y + 1 := by
      have hl := Real.log_le_log hp (show (⌈x / y⌉₊ : ℝ) ≤ 2 * (x/y) by linarith)
      rw [Real.log_mul (by norm_num) hxy.ne', Real.log_div hx.ne' hy.ne'] at hl
      unfold bits
      rw [← sub_div, ← div_self h2.ne', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) h2.le
    exact hu.trans (add_le_add_left (le_max_left _ _) _)

private theorem sqrt_allowance {n u : ℝ} (hn : 0 ≤ n) (hu : u ≤ 2*n+2) :
    Real.sqrt (1+u) ≤ 2 * Real.sqrt (n+1) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-- Combine the two rounding bounds with a capped alphabet and the size
estimate for the progression-free set. Here p, z, a and u denote the binary
logarithms of P, B, g and r. The second conclusion bounds the cost of (4). -/
theorem upper_from_logs {n x y p z a u A J : ℝ}
    (hn : 0 ≤ n) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (hp : p ≤ max (n-x) 0 + 1)
    (hz : min (2*n) y - J * Real.sqrt (n+1) ≤ z)
    (hcap : z ≤ 2*n)
    (hset : z - A * Real.sqrt (1+z) ≤ a)
    (hu : u ≤ max (p-a) 0 + 1) :
    u ≤ max (n-x-y) 0 + (J + 2*A + 2) * Real.sqrt (n+1) ∧
    Real.sqrt (1+u) ≤ 2 * Real.sqrt (n+1) := by
  have hs : 1 ≤ Real.sqrt (n+1) := Real.one_le_sqrt.mpr (by linarith)
  have hz' := mul_le_mul_of_nonneg_left (sqrt_allowance hn (show z ≤ 2*n+2 by linarith)) hA
  have hd : 0 ≤ (J + 2*A) * Real.sqrt (n+1) := by positivity
  have hm := le_max_left (n-x-y) (0:ℝ)
  have hm' := le_max_right (n-x-y) (0:ℝ)
  constructor
  · have hpa : p - a ≤ max (n-x-y) 0 + (J+2*A) * Real.sqrt (n+1) + 1 := by
      rcases le_total 0 (n-x) with h | h
      · rw [max_eq_left h] at hp
        rcases le_total (2*n) y with h' | h'
        · rw [min_eq_left h'] at hz
          linarith
        · rw [min_eq_right h'] at hz
          linarith
      · rw [max_eq_right h] at hp
        linarith
    have := max_le hpa (show 0 ≤ _ by linarith)
    linarith
  · have hp' := hp.trans (show max (n-x) 0 + 1 ≤ n+1 from
      add_le_add_left (max_le (by linarith) hn) _)
    have hpa := max_le (show p-a ≤ n+1 by linarith) (by linarith : 0 ≤ n+1)
    apply sqrt_allowance hn
    linarith

theorem bits_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ bits x :=
  div_nonneg (Real.log_nonneg hx) (Real.log_nonneg (by norm_num))

theorem bits_two_pow (n : ℕ) : bits ((2:ℝ)^n) = n := by
  unfold bits
  rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- Quantitative finite upper bound. The rounded block and copy counts are
the actual natural ceilings. Assumptions hz, hcap and hset quantify the
alphabet and set-size estimates, while hcopy is the exact copying estimate
(4). Their proofs by construction are separate inputs. -/
theorem rounded_network_upper {n M b q P B g r : ℕ} {A J D τ C : ℝ}
    (hM : 0 < M) (hg : 0 < g) (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (hP : P = ⌈(2:ℝ)^n / min (M:ℝ) ((2:ℝ)^n)⌉₊)
    (hr : r = ⌈(P:ℝ)/g⌉₊)
    (hz : min (2*(n:ℝ)) (discount b q) - J * Real.sqrt ((n:ℝ)+1) ≤ bits B)
    (hcap : bits B ≤ 2*(n:ℝ))
    (hset : bits B - A * Real.sqrt (1+bits B) ≤ bits g)
    (hcopy : C ≤ τ * bits r + D * Real.sqrt (1+bits r)) :
    bits r ≤ max ((n:ℝ)-bits M-discount b q) 0 + (J+2*A+2) * Real.sqrt ((n:ℝ)+1) ∧
    C ≤ τ * max ((n:ℝ)-bits M-discount b q) 0 +
      (τ * (J+2*A+2) + 2*D) * Real.sqrt ((n:ℝ)+1) := by
  have h2 : 0 < (2:ℝ)^n := by positivity
  have hM' : 0 < (M:ℝ) := by positivity
  have hmin := lt_min hM' h2
  have hpos : 0 < P := hP.symm ▸ Nat.ceil_pos.mpr (div_pos h2 hmin)
  have hp : bits P ≤ max ((n:ℝ)-bits M) 0 + 1 := by
    rw [hP]
    have h := ceil_bits h2 hmin
    rw [bits_two_pow] at h
    rcases le_total (M:ℝ) ((2:ℝ)^n) with hl | hl
    · rw [min_eq_left hl] at h ⊢
      exact h
    · rw [min_eq_right hl] at h ⊢
      rw [bits_two_pow, sub_self, max_self] at h
      exact h.trans (add_le_add_left (le_max_right _ _) _)
  have hu : bits r ≤ max (bits P - bits g) 0 + 1 := by
    rw [hr]
    exact ceil_bits (by positivity) (by positivity)
  have hx := bits_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast hM)
  have ha := bits_nonneg (show 1 ≤ (g:ℝ) by exact_mod_cast hg)
  obtain ⟨hub, hs⟩ := upper_from_logs (Nat.cast_nonneg n) hx ha hA hJ hp hz hcap hset hu
  refine ⟨hub, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hub hτ
  have h₂ := mul_le_mul_of_nonneg_left hs hD
  linarith only [hcopy, h₁, h₂]


def alphabetLoss (k : ℕ) : ℝ := bits ((k:ℝ)^2+1) + 2 / Real.log 2

theorem alphabetLoss_nonneg (k : ℕ) : 0 ≤ alphabetLoss k :=
  add_nonneg (bits_nonneg (by linarith [sq_nonneg (k:ℝ)]))
    (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

private theorem bits_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : bits x ≤ bits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_nonneg (by norm_num))

private theorem bits_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x*y) = bits x + bits y := by
  unfold bits
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private theorem bits_sqrt {x : ℝ} (hx : 0 < x) :
    bits x ≤ (2 / Real.log 2) * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  unfold bits
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))

private theorem scale_alphabet {k q n b t : ℝ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : 0 ≤ n) (ht : 1 ≤ t)
    (hb : b ≤ t * ((k-1)*(q+k*n))) :
    1 + b / q ≤ t * ((k^2+1)*(n+1)) := by
  have hk' : 0 < k := by linarith
  have hq' : 0 < q := by linarith
  have ht' : 0 < t := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ k*n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hk hq'.le
  have h₃ : q + k*n ≤ k*(n+1)*q := by linarith only [h₁,h₂,hq]
  have h₄ := mul_le_mul (show k-1 ≤ k by linarith) h₃
    (by positivity : 0 ≤ q+k*n) hk'.le
  have h₅ := mul_le_mul_of_nonneg_left h₄ ht'.le
  have h₆ : b / q ≤ t * (k^2*(n+1)) := by
    apply (div_le_iff₀ hq').mpr
    linarith only [hb, h₅]
  have h₇ := mul_nonneg ht'.le hn
  linarith only [h₆, h₇, ht]

/-- The exact integer alphabet used by the arithmetic block construction. -/
def alphabet (n k b q : ℕ) : ℕ :=
  min (2^(2*n)) (1 + ⌊(b:ℝ) / (((k:ℝ)-1)*(q+(k:ℝ)*n))⌋₊)

/-- A uniform bound on both losses from the denominator floor and the cap. -/
theorem alphabet_estimate (n k b q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    min (2*(n:ℝ)) (discount b q) - alphabetLoss k * Real.sqrt ((n:ℝ)+1) ≤
      bits (alphabet n k b q) ∧ bits (alphabet n k b q) ≤ 2*(n:ℝ) := by
  let d := ((k:ℝ)-1)*(q+(k:ℝ)*n)
  let t := 1 + ⌊(b:ℝ) / d⌋₊
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := mul_pos (by linarith) (by positivity)
  have ht : 1 ≤ (t:ℝ) := by
    unfold t
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hb : (b:ℝ) ≤ (t:ℝ)*d := by
    apply (div_le_iff₀ hd).mp
    unfold t
    push_cast
    linarith only [Nat.lt_floor_add_one ((b:ℝ)/d)]
  have hscale := scale_alphabet hk' hq' (Nat.cast_nonneg n) ht hb
  have hlog := bits_mono (by positivity) hscale
  rw [bits_mul (by linarith) (by positivity), bits_mul (by positivity) (by positivity)] at hlog
  have hs := Real.one_le_sqrt.mpr (show 1 ≤ (n:ℝ)+1 by simp)
  have hconst := mul_le_mul_of_nonneg_left hs
    (bits_nonneg (show 1 ≤ (k:ℝ)^2+1 by linarith [sq_nonneg (k:ℝ)]))
  have hmin₁ := min_le_left (2*(n:ℝ)) (discount b q)
  have hmin₂ := min_le_right (2*(n:ℝ)) (discount b q)
  have hpow : bits ((2^(2*n):ℕ):ℝ) = 2*(n:ℝ) := by
    push_cast
    rw [bits_two_pow]
    push_cast
    rfl
  change _ ≤ bits (min (2^(2*n)) t : ℕ) ∧ bits (min (2^(2*n)) t : ℕ) ≤ _
  rcases le_total (2^(2*n)) t with h | h
  · rw [min_eq_left h, hpow]
    exact ⟨le_trans (sub_le_self _ (mul_nonneg (alphabetLoss_nonneg k)
      (Real.sqrt_nonneg _))) hmin₁, le_rfl⟩
  · rw [min_eq_right h]
    constructor
    · unfold alphabetLoss
      unfold discount at hmin₂ ⊢
      linarith only [hlog, hconst, hmin₂, bits_sqrt (show 0 < (n:ℝ)+1 by positivity)]
    · rw [← hpow]
      exact bits_mono (by linarith) (by exact_mod_cast h)

/-- With the stated P, r and B, the only substantive construction estimates
left as inputs are the size of the progression-free set and the copying
cost, now with both implicit constants A and D exposed. -/
theorem upper_of_construction {n k M b q P g r : ℕ} {A D τ C : ℝ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) (hM : 0 < M) (hg : 0 < g)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (hP : P = ⌈(2:ℝ)^n / min (M:ℝ) ((2:ℝ)^n)⌉₊)
    (hr : r = ⌈(P:ℝ)/g⌉₊)
    (hset : bits (alphabet n k b q) - A * Real.sqrt (1+bits (alphabet n k b q)) ≤ bits g)
    (hcopy : C ≤ τ * bits r + D * Real.sqrt (1+bits r)) :
    C ≤ τ * max ((n:ℝ)-bits M-discount b q) 0 +
      (τ * (alphabetLoss k + 2*A+2) + 2*D) * Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨hz, hcap⟩ := alphabet_estimate n k b q hk hq
  exact (rounded_network_upper hM hg hA (alphabetLoss_nonneg k) hD hτ
    hP hr hz hcap hset hcopy).2


private theorem copy_eq_one {n M P g r : ℕ}
    (hM : 0 < M) (hg : 0 < g)
    (hP : P = ⌈(2:ℝ)^n / min (M:ℝ) ((2:ℝ)^n)⌉₊)
    (hr : r = ⌈(P:ℝ)/g⌉₊)
    (hbits : (n:ℝ) ≤ bits M + bits g) : r = 1 := by
  have h2 : 0 < (2:ℝ)^n := by positivity
  have hmin := lt_min (show 0 < (M:ℝ) by positivity) h2
  have hpos : 0 < P := hP.symm ▸ Nat.ceil_pos.mpr (div_pos h2 hmin)
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hbits' : bits ((2:ℝ)^n) ≤ bits ((M:ℝ)*g) := by
    rw [bits_two_pow, bits_mul (by positivity) (by positivity)]
    exact hbits
  have hpow : (2:ℝ)^n ≤ (M:ℝ)*g := by
    unfold bits at hbits'
    apply (Real.log_le_log_iff h2 (by positivity)).mp
    exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hbits'
  have hPg : P ≤ g := by
    rw [hP, Nat.ceil_le, div_le_iff₀ hmin, mul_comm]
    rcases le_total (M:ℝ) ((2:ℝ)^n) with h | h
    · rw [min_eq_left h]
      exact hpow
    · rw [min_eq_right h]
      exact le_mul_of_one_le_right h2.le hg'
  rw [hr]
  apply le_antisymm
  · rw [Nat.ceil_le, Nat.cast_one, div_le_one (by positivity)]
    exact_mod_cast hPg
  · exact Nat.ceil_pos.mpr (by positivity)

/-- Strict surplus implies a single copy label for all large n, a stronger
conclusion than sublinear cost. No assumption about the price of copying
one label is needed to prove the count. -/
theorem eventual_one_copy {k : ℕ} {M b q P g r : ℕ → ℕ} {ρ σ A : ℝ}
    (hk : 2 ≤ k) (hA : 0 ≤ A)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (hy : Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 σ))
    (hsurplus : 1 < ρ + σ)
    (hdata : ∀ᶠ n : ℕ in atTop, 1 ≤ q n ∧ 0 < M n ∧ 0 < g n ∧
      P n = ⌈(2:ℝ)^n / min (M n:ℝ) ((2:ℝ)^n)⌉₊ ∧
      r n = ⌈(P n:ℝ)/g n⌉₊ ∧
      bits (alphabet n k (b n) (q n)) -
        A * Real.sqrt (1+bits (alphabet n k (b n) (q n))) ≤ bits (g n)) :
    ∀ᶠ n : ℕ in atTop, r n = 1 := by
  let K := alphabetLoss k + 2*A
  have he := sqrt_sublinear K
  have ht := (hm.add hy).sub he
  rw [sub_zero] at ht
  filter_upwards [hdata, ht.eventually (lt_mem_nhds hsurplus),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)), eventually_gt_atTop (0:ℕ)]
      with n h hsum hcap hn
  obtain ⟨hq,hM,hg,hP,hr,hset⟩ := h
  apply copy_eq_one hM hg hP hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change 1 < bits (M n) / n + discount (b n) (q n) / n -
      K * Real.sqrt ((n:ℝ)+1) / n at hsum
  rw [← add_div, ← sub_div, lt_div_iff₀ hn', one_mul] at hsum
  change K * Real.sqrt ((n:ℝ)+1) / n < 1 at hcap
  rw [div_lt_one hn'] at hcap
  have hx := bits_nonneg (show 1 ≤ (M n:ℝ) by exact_mod_cast hM)
  obtain ⟨hz,hz'⟩ := alphabet_estimate n k (b n) (q n) hk hq
  have hs := mul_le_mul_of_nonneg_left
    (sqrt_allowance hn'.le (show bits (alphabet n k (b n) (q n)) ≤ 2*(n:ℝ)+2 by linarith)) hA
  unfold K at hsum hcap
  rcases le_total (2*(n:ℝ)) (discount (b n) (q n)) with h | h
  · rw [min_eq_left h] at hz
    linarith only [hz, hcap, hs, hset, hx]
  · rw [min_eq_right h] at hz
    linarith only [hz, hsum, hs, hset]

/-- A polynomial allowance in b/q gives zero asymptotic discount. -/
theorem polynomial_discount {b q : ℕ → ℕ} {H : ℝ} (p : ℕ) (hH : 1 ≤ H)
    (hpoly : ∀ᶠ n : ℕ in atTop, 1 + (b n:ℝ) / q n ≤ H * ((n:ℝ)+1)^p) :
    Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 0) := by
  have lower : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have upper := sqrt_sublinear (bits H + (p:ℝ) * (2 / Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards with n
    exact div_nonneg (bits_nonneg (le_add_of_nonneg_right (by positivity))) (Nat.cast_nonneg n)
  · filter_upwards [hpoly] with n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have h := bits_mono (by positivity) hn
    rw [bits_mul (by linarith) (by positivity)] at h
    have hp : bits (((n:ℝ)+1)^p) = (p:ℝ) * bits ((n:ℝ)+1) := by
      unfold bits
      rw [Real.log_pow, mul_div_assoc]
    rw [hp] at h
    have hc := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr
      (show 1 ≤ (n:ℝ)+1 by simp)) (bits_nonneg hH)
    have ht := mul_le_mul_of_nonneg_left (bits_sqrt (show 0 < (n:ℝ)+1 by positivity))
      (Nat.cast_nonneg p)
    unfold discount
    linarith only [h, hc, ht]

/-- Rate from the finite cut inequality and the explicit construction data.
The lower expression has the parenthesization of the finite cut threshold.
No asymptotic upper bound on the cost is postulated here. -/
theorem network_rate_of_construction {C : ℕ → ℝ} {M b q : ℕ → ℕ}
    {k : ℕ} {τ ρ σ A D : ℝ} (hk : 2 ≤ k)
    (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hm : Tendsto (normalized fun n => bits (M n)) atTop (𝓝 ρ))
    (hy : Tendsto (normalized fun n => discount (b n) (q n)) atTop (𝓝 σ))
    (lo : ∀ᶠ n : ℕ in atTop, τ * max ((n:ℝ) - bits (M n) - discount (b n) (q n)
      - 6 * k - bits k) 0 ≤ C n)
    (data : ∀ᶠ n : ℕ in atTop, 1 ≤ q n ∧ 0 < M n ∧ ∃ P g r : ℕ,
      0 < g ∧ P = ⌈(2:ℝ)^n / min (M n:ℝ) ((2:ℝ)^n)⌉₊ ∧ r = ⌈(P:ℝ)/g⌉₊ ∧
      bits (alphabet n k (b n) (q n)) -
        A * Real.sqrt (1+bits (alphabet n k (b n) (q n))) ≤ bits g ∧
      C n ≤ τ * bits r + D * Real.sqrt (1+bits r)) :
    Tendsto (normalized C) atTop (𝓝 (τ * max (1 - ρ - σ) 0)) := by
  apply network_rate (D := τ * (alphabetLoss k + 2*A + 2) + 2*D) k hm hy
  · simpa only [sub_add_eq_sub_sub] using lo
  · filter_upwards [data] with n h
    obtain ⟨hq,hM,P,g,r,hg,hP,hr,hset,hcopy⟩ := h
    exact upper_of_construction hk hq hM hg hA hD hτ hP hr hset hcopy

end
end Discovery.Rate
