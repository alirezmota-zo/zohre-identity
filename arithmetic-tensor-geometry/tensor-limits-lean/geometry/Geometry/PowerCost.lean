import Geometry.Limit
import Mathlib.Analysis.SpecificLimits.Normed

namespace TensorLimits.Lifts
open Filter Topology

theorem poly_descent_rate (r d : ℕ) {x : ℝ} (hx : (r:ℝ) < x) :
    ∃ v : ℕ, 0 < v ∧ ((4 * (v+1)^d * r^v : ℕ):ℝ) < x^v := by
  have xp : 0 < x := lt_of_le_of_lt (by positivity) hx
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one d
    (by positivity : (0:ℝ) ≤ r/x) ((div_lt_one xp).mpr hx)
  have hb := ht.eventually (gt_mem_nhds (show (0:ℝ) < (4*2^d)⁻¹ by positivity))
  obtain ⟨v,hv,h⟩ := ((eventually_gt_atTop 0).and hb).exists
  refine ⟨v,hv,?_⟩
  push_cast
  have he : (v:ℝ)+1 ≤ 2*v := by
    linarith [show (1:ℝ) ≤ v by exact_mod_cast hv]
  have hk : (v:ℝ)^d * ((r:ℝ)/x)^v < (4*2^d)⁻¹ := h
  have hh := mul_lt_mul_of_pos_left hk (show (0:ℝ) < 4*2^d by positivity)
  rw [mul_inv_cancel₀ (by positivity),div_pow, ← mul_div_assoc, ← mul_div_assoc,
    div_lt_iff₀ (pow_pos xp _), one_mul] at hh
  calc
    _ ≤ 4*(2*(v:ℝ))^d*r^v := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he d) (by positivity))
      (by positivity)
    _ = 4*2^d*((v:ℝ)^d)*r^v := by ring
    _ < _ := by simpa only [mul_assoc] using hh
end TensorLimits.Lifts
