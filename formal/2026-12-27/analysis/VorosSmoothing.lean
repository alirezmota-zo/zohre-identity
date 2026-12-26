import VorosKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summing the dyadic contour estimates for consecutive errors

Section 2. The contour decomposition and its oscillatory block estimates
are analytic inputs. The two finite constants in this file need not be sharp.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Finset Filter
open scoped Topology

variable {B L n y : ℝ}

theorem geometric_blocks {f : ℕ → ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hf : ∀ j : ℕ, |f j| ≤ B*(L+j)*(3/4)^j)
    (hy : Tendsto (fun m => ∑ j ∈ range m, f j) atTop (𝓝 y)) :
    |y| ≤ 16*B*L := by
  let P (j : ℕ) := B * (4*(L+j)+12) * (3/4)^j
  have hstep (j : ℕ) : |f j| ≤ P j - P (j+1) := by
    refine (hf j).trans_eq ?_
    unfold P
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  apply le_of_tendsto hy.abs
  refine Eventually.of_forall fun m => ?_
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hstep j)).trans ?_)
  rw [sum_range_sub' P]
  have hpos : 0 ≤ P m := by
    have : 0 < L := by linarith
    unfold P
    positivity
  refine (sub_le_self _ hpos).trans ?_
  simp only [P, Nat.cast_zero, add_zero, pow_zero, mul_one]
  nlinarith

/-- The bounded-height and model terms are collected in r. There are
at most 3L low blocks. The first high block has D comparable to n. -/
def Contour (n B X : ℝ) : Prop :=
  let L := log n
  ∃ (m : ℕ) (f g : ℕ → ℝ) (r y : ℝ),
    (m : ℝ) ≤ 3*L ∧
    |r| ≤ B/√n * L ∧
    (∀ j < m, |f j| ≤ B/√n * L) ∧
    (∀ j : ℕ, |g j| ≤ B/√n * (L+j) * (3/4)^j) ∧
    Tendsto (fun k => ∑ j ∈ range k, g j) atTop (𝓝 y) ∧
    |X| = |r + (∑ j ∈ range m, f j) + y|

theorem from_contour {X : ℝ} (hB : 0 ≤ B) (hn : 0 < n) (hL : 1 ≤ log n)
    (h : Contour n B X) :
    |X| ≤ 20 * B * ((log n)^2 / √n) := by
  obtain ⟨m,f,g,r,y,hm,hr,hf,hg,hy,hx⟩ := h
  have h1 := geometric_blocks (div_nonneg hB (sqrt_nonneg _)) hL hg hy
  have h2 : |∑ j ∈ range m, f j| ≤ 3 * log n * (B/√n*log n) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun j hj => hf j (mem_range.mp hj))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hm
      (mul_nonneg (by positivity) (by linarith))
  rw [hx]
  refine (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add hr h2)) h1).trans ?_)
  have hh := mul_le_mul_of_nonneg_left (show log n ≤ (log n)^2 by nlinarith)
    (show 0 ≤ B/√n by positivity)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

def pair (n x y : ℝ) := n/2*(x+y) - 1/4
def triple (n x y z : ℝ) := n/4*(x+2*y+z) - 1/4

theorem triple_identity {x y z : ℝ} (hn : 2 ≤ n) :
    triple n x y z = (pair n x y + pair (n-1) y z)/2 +
      (pair (n-1) y z + 1/4)/(2*(n-1)) := by
  have he : 0 < n-1 := by linarith
  unfold pair triple
  field_simp
  ring

theorem three_term {x y z : ℝ} (hn : 2 ≤ n) (hL : 1 ≤ log n) (hB : 1 ≤ B)
    (hc : Contour n B (pair n x y + pair (n-1) y z))
    (hr : |pair (n-1) y z| ≤ B*√n*log n) :
    |pair n x y + pair (n-1) y z| ≤ 20*B*((log n)^2 / √n) ∧
    |triple n x y z| ≤ 12*B*((log n)^2 / √n) := by
  have hp : 0 < n := by linarith
  have hs : 1 ≤ √n := by nlinarith [sq_sqrt hp.le, sqrt_nonneg n]
  have hB' : 0 < B := by linarith
  have hL' : 0 < log n := by linarith
  have h := from_contour hB'.le hp hL hc
  refine ⟨h,?_⟩
  rw [triple_identity hn]
  have hk : |pair (n-1) y z + 1/4| ≤ 2 * B*√n*log n := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/4)]
    linarith [one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hs) hL]
  have h1 : |(pair (n-1) y z + 1/4)/(2*(n-1))| ≤ 2*B*((log n)^2 / √n) := by
    rw [abs_div, abs_of_nonneg (by linarith : 0 ≤ 2*(n-1))]
    refine (div_le_div_of_nonneg_right hk (by linarith : 0 ≤ 2*(n-1))).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (sqrt_pos.mpr hp)]
    have hx : log n * n ≤ (log n)^2 * (2*(n-1)) :=
      mul_le_mul (by nlinarith) (by linarith) hp.le (sq_nonneg _)
    rw [show 2*B*√n*log n*√n = 2*B*(log n*n) by
      calc
        _ = 2*B*(log n*(√n)^2) := by ring
        _ = _ := by rw [sq_sqrt hp.le]]
    linarith only [mul_le_mul_of_nonneg_left hx hB'.le]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
  linarith only [h,h1]

theorem smoothing {δ : ℕ → ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ n : ℕ in atTop,
      Contour n B (pair n (δ n) (δ (n-1)) + pair (n-1) (δ (n-1)) (δ (n-2))) ∧
      |pair (n-1) (δ (n-1)) (δ (n-2))| ≤ B * √n * log n) :
    ∀ᶠ n : ℕ in atTop,
      |pair n (δ n) (δ (n-1)) + pair (n-1) (δ (n-1)) (δ (n-2))| ≤
        20*B*((log n)^2 / √n) ∧
      |triple n (δ n) (δ (n-1)) (δ (n-2))| ≤ 12*B*((log n)^2 / √n) := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2]
    with n h1 h2 h3
  exact three_term (by exact_mod_cast h3) h2 hB h1.1 h1.2

#print axioms geometric_blocks
#print axioms from_contour
#print axioms triple_identity
#print axioms three_term
#print axioms smoothing
end Voros
