import SignTransfer

/-! Passing from growth on a subsequence to large values of both signs.
The slit expansion, slow variation and growth are analytic hypotheses.
Formal development assisted by Astra (OpenAI Codex). -/
noncomputable section
namespace SignTransfer
open Real Filter Asymptotics Topology

theorem neighbors {b s : ℝ} (hb : 0 ≤ b) (hs : b < s) :
    ∀ᶠ n : ℕ in atTop, 8 * ((n : ℝ) + 1) ^ b ≤ (n : ℝ)^s := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (8*2^b))] with n hn hp
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  change 8*2^b ≤ (n:ℝ)^(s-b) at hp
  calc
    _ ≤ 8 * ((2:ℝ)*n) ^ b := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hb)
        (by norm_num)
    _ = (8*2^b)*(n:ℝ)^b := by rw [Real.mul_rpow (by norm_num) hn'.le,mul_assoc]
    _ ≤ (n:ℝ)^(s-b)*(n:ℝ)^b := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add hn',sub_add_cancel]

theorem small_model {m : ℕ → ℝ} (hm : m =O[atTop] (fun n => log (n:ℝ)))
    {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, |m n| ≤ (n:ℝ)^s/8 ∧ |m (n+1)| ≤ (n:ℝ)^s/8 := by
  have h := hm.trans_isLittleO ((isLittleO_log_rpow_atTop hs).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h1 := h.def (by norm_num : (0:ℝ) < 1/8)
  have h2 := h.def (by positivity : (0:ℝ) < 1/(8*2^s))
  have h3 : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [h1, h3.eventually h2, eventually_ge_atTop 1] with n ha hd hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
    (Nat.cast_nonneg _) _)] at ha hd
  refine ⟨by linarith, hd.trans ?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ 1/(8*2^s) * ((2:ℝ)*n)^s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) hs.le) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; field_simp

theorem signs {L v m : ℕ → ℝ} {b s : ℝ} (hb : 0 ≤ b) (hs : b < s)
    (he : ∀ᶠ n : ℕ in atTop, L n = m n + (-1:ℝ)^n * v n)
    (hm : m =O[atTop] (fun n => log (n:ℝ)))
    (hd : Tendsto (fun n => v (n+1) - v n) atTop (𝓝 0))
    (hg : ∃ᶠ n : ℕ in atTop, (n:ℝ)^s < |v n|) :
    (∃ᶠ n : ℕ in atTop, (n:ℝ)^b < L n) ∧
    (∃ᶠ n : ℕ in atTop, L n < -(n:ℝ)^b) := by
  have h3 : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_succ n) tendsto_id
  have hp : ∃ᶠ n : ℕ in atTop,
      ((n:ℝ)^b < L n ∧ L (n+1) < -((n:ℝ)+1)^b) ∨
      (L n < -(n:ℝ)^b ∧ ((n:ℝ)+1)^b < L (n+1)) := by
    have hu := (he.and (h3.eventually he)).and ((neighbors hb hs).and
      ((small_model hm (lt_of_le_of_lt hb hs)).and
        (hd.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)))))
    apply (hg.and_eventually hu).mono
    rintro n ⟨h,⟨h₀,h₁⟩,h₂,⟨h₃,h₄⟩,h₅⟩
    have hy := Real.rpow_le_rpow (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      (show (n:ℝ) ≤ n+1 by linarith) hb
    have hz := Real.one_le_rpow (show (1:ℝ) ≤ n+1 by simp) hb
    have hv : (n:ℝ)^s < |(-1:ℝ)^n*v n| := by rw [abs_mul,abs_neg_one_pow,one_mul]; exact h
    have ht : |(-1:ℝ)^n*v (n+1) - (-1:ℝ)^n*v n| < 1 := by
      rw [← mul_sub,abs_mul,abs_neg_one_pow,one_mul]; exact h₅
    rw [pow_succ,mul_neg_one,neg_mul] at h₁
    rw [abs_le] at h₃ h₄
    rw [abs_lt] at ht
    rcases lt_abs.mp hv with hpos|hneg
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  rw [frequently_atTop] at hp
  constructor
  · apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,h|h⟩ := hp N
    · exact ⟨n,hn,h.1⟩
    · exact ⟨n+1,by omega,by simpa using h.2⟩
  · apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,h|h⟩ := hp N
    · exact ⟨n+1,by omega,by simpa using h.2⟩
    · exact ⟨n,hn,h.1⟩

#print axioms neighbors
#print axioms small_model
#print axioms signs
end SignTransfer
end
