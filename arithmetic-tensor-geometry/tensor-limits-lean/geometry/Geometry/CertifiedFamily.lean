import Geometry.PowerPadding

/-!
# Lower half of Theorem 3.2 for any catalogue containing certified powers

The scheduling hypothesis only refers to a single certified Boolean cube
at a time. The loss parameter C can be arbitrarily large and depend on it.
All positive even moduli and all strict grid tolerances are simultaneous.
-/
noncomputable section
namespace TensorLimits.Lifts
open TensorLimits.Extremal

def ContainsCertificates (T : ∀ n : ℕ, Cube (Fin (2^n))) (a : ℝ) : Prop :=
  ∀ (d : ℕ) (P : Cube (Fin d)), 2 ≤ d → IsBinary P →
    (∃ r, HasLift P 2 r ∧ (r:ℝ) < (d:ℝ)^a) →
      ∃ C n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ, 0 < m ∧ 2^n ≤ C*d^m ∧
        ∃ f : Axis (Fin d) m → Fin (2^n), ∀ x y z,
          T n (f x) (f y) (f z) = power P m x y z

theorem absorb_loss {g h : ℝ} (hg : 0 < g) (hh : g < h) (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d m : ℕ, 2^n ≤ C*d^m →
      ((2:ℝ)^n)^g < ((d:ℝ)^h)^m := by
  have hp := hg.trans hh
  have hr : 1 < (2:ℝ)^h / 2^g :=
    (one_lt_div (by positivity)).mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hh)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((C:ℝ)^h) hr
  refine ⟨k,?_⟩
  intro n hn d m hd
  have he := hk.trans_le (pow_le_pow_right₀ hr.le hn)
  rw [div_pow,lt_div_iff₀ (by positivity),Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) h,
    Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) g] at he
  have hcast : (2:ℝ)^n ≤ (C:ℝ)*(d:ℝ)^m := by exact_mod_cast hd
  have hc := Real.rpow_le_rpow (by positivity) hcast hp.le
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_pow_comm (by positivity : 0 ≤ (d:ℝ))] at hc
  exact lt_of_mul_lt_mul_left (he.trans_le hc) (by positivity)

theorem certified_lower {T : ∀ n : ℕ, Cube (Fin (2^n))} {a g : ℝ}
    (h : ContainsCertificates T a) (hg : 0 < g) (ha : g < a) (he : a ≤ alpha) :
    ∃ n₀, ∀ n ≥ n₀, ∀ w : ℤ, 2 ∣ w → ∀ b r : ℕ, ∀ K : ℚ, (2:ℚ)^b < K →
      BorderReading (T n) w K b r → ((2:ℝ)^n)^g < (r:ℝ) := by
  obtain ⟨u,hu,hu'⟩ := exists_between ha
  obtain ⟨d,P,hd,hb,hR,hc⟩ := padded_witness (hg.trans hu) hu' he
  obtain ⟨C,n₁,h₁⟩ := h d P hd hb hc
  obtain ⟨n₂,h₂⟩ := absorb_loss hg hu C
  refine ⟨n₁+n₂,?_⟩
  intro n hn w hw b r K hk hr
  obtain ⟨m,hm,hsize,f,hf⟩ := h₁ n (by omega)
  exact (h₂ n (by omega) d m hsize).trans
    ((pow_lt_pow_left₀ hR (by positivity) hm.ne').trans_le (hr.block_lower hk hw hm f f f hf))

theorem certified_coupled {T : ∀ n : ℕ, Cube (Fin (2^n))} {a g : ℝ}
    (h : ContainsCertificates T a) (hg : 0 < g) (ha : g < a) (he : a ≤ alpha) :
    ∃ n₀, ∀ n ≥ n₀, ∀ q b r : ℕ, b < q+3*n → BorderCoupled (T n) n q b r →
      ((2:ℝ)^n)^g < budget (q+3*n) b r := by
  obtain ⟨n₀,h₀⟩ := certified_lower h hg ha he
  refine ⟨n₀,?_⟩
  intro n hn q b r hb hc
  exact (h₀ n hn _ (dvd_pow_self _ hc.1.ne') b r _
    (pow_lt_pow_right₀ (by norm_num) hb) hc.2.2).trans_le (count_le_budget _ _ _)

end TensorLimits.Lifts
