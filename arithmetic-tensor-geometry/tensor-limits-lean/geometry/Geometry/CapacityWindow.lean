import Geometry.JointScale
import Geometry.DigitGraphUpper

/-! From the counting estimate of Theorem 5.1 to the upper half of
Corollary 5.2. The hypothesis is the actual finite counting estimate. -/
noncomputable section
namespace TensorLimits.CapacityWindow
open TensorLimits.Prediction TensorLimits.Entropy

def width (k B : ℝ) := lg (2*k*B)
def room (k N B : ℝ) := 2+N/width k B
def psi (k N B : ℝ) := 2+width k B / N + lg (2+B/k) / lg (room k N B)

variable {k N B c : ℝ}

lemma width_one (hk : 1 ≤ k) (hb : 1 ≤ B) : 1 ≤ width k B := by
  apply lg_two.symm.le.trans
  apply lg_mono (by norm_num)
  nlinarith

theorem bounded_psi (hk : 1 ≤ k) (hb : 1 ≤ B) (hc : 0 ≤ c)
    (hn : width k B ≤ N) (hr : B ≤ k*(room k N B)^c) :
    psi k N B ≤ 5 + c := by
  have hw := width_one hk hb
  have hw' : 0 < width k B := by linarith
  have hn' : 0 < N := by linarith
  have hk' : 0 < k := by linarith
  let x := room k N B
  have hx : 2 ≤ x := le_add_of_nonneg_right (by positivity : 0 ≤ N/width k B)
  have hp : 0 < x := by linarith
  have hG : 1 ≤ lg x := lg_two.symm.le.trans (lg_mono (by norm_num) hx)
  have ht : B/k ≤ x^c := (div_le_iff₀ hk').mpr (by rw [mul_comm]; exact hr)
  have hu : 2+B/k ≤ 2^2*x^c := by
    have hx' : 1 ≤ x^c := Real.one_le_rpow (by linarith) hc
    linarith
  have hb' : 0 < B := by linarith
  have hlog := lg_mono (by positivity) hu
  have hv : lg (2^2*x^c) = 2+c*lg x := by
    unfold lg
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow hp,add_div,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
    push_cast
    ring
  have hh : lg (2+B/k) / lg x ≤ 2+c := by
    rw [div_le_iff₀ (by linarith)]
    apply hlog.trans
    rw [hv]
    linarith only [hG]
  have := (div_le_one hn').mpr hn
  change 2 + width k B / N + lg (2+B/k) / lg x ≤ 5+c
  linarith

theorem corollary_5_2_upper {D m : ℕ} {C : ℝ} (hk : 1 ≤ k) (hb : 1 ≤ B) (hc : 0 ≤ c)
    (hn : width k B ≤ N) (hr : B ≤ k*(room k N B)^c) (hC : 0 ≤ C)
    (U : Set (Fin D → Bool)) (hcount : lg U.ncard ≤ C * min (D:ℝ) (k*N*B*lg (psi k N B)))
    (v : Fin m → Fin D) (hv : ∀ f : Fin m → Bool, ∃ F ∈ U, ∀ i, F (v i) = f i) :
    (m:ℝ) ≤ C * lg (5+c) * min (D:ℝ) (k*N*B) := by
  have hw := width_one hk hb
  have hw' : 0 < width k B := by linarith
  have hn' : 0 < N := by linarith
  have hk' : 0 < k := by linarith
  have hb' : 0 < B := by linarith
  have hx : 1 ≤ lg (room k N B) := lg_two.symm.le.trans (lg_mono (by norm_num)
    (le_add_of_nonneg_right (by positivity : 0 ≤ N/width k B)))
  have hy : 1 ≤ lg (2+B/k) := lg_two.symm.le.trans (lg_mono (by norm_num)
    (le_add_of_nonneg_right (by positivity)))
  have hpos : 0 < psi k N B := by
    have hv' : 0 ≤ lg (2+B/k) / lg (room k N B) := div_nonneg (by linarith) (by linarith)
    unfold psi; positivity
  have hl := lg_mono hpos (bounded_psi hk hb hc hn hr)
  have hge : 1 ≤ lg (5+c) := lg_two.symm.le.trans (lg_mono (by norm_num) (by linarith))
  have hd : (2:ℝ)^m ≤ U.ncard := by exact_mod_cast DigitGraph.shattering_implies_count U v hv
  have hm := lg_mono (by positivity) hd
  rw [lg_dyadic] at hm
  apply (hm.trans hcount).trans
  rw [mul_assoc C (lg (5+c)),mul_min_of_nonneg _ _ (by linarith : 0 ≤ lg (5+c))]
  apply mul_le_mul_of_nonneg_left _ hC
  apply min_le_min
  · exact le_mul_of_one_le_left (by positivity) hge
  · rw [mul_comm (lg (5+c))]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
end TensorLimits.CapacityWindow
