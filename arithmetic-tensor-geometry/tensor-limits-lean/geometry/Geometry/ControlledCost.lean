import Geometry.ControlledLaw

/-! The real-valued cost law without a restriction on b.
The tolerance and the ordinary and border semantics are those of
TensorLimits.Persistence. -/
namespace TensorLimits.Controlled
open TensorLimits.Blocks TensorLimits.Persistence TensorLimits.Extremal

def prices (mode : Mode) (n q : ℕ) : Set ℝ :=
  {c | ∃ b M : ℕ, Coupled mode (family n) q b M ∧ c = Lifts.budget (q+3*n) b M}

theorem clear_budget {n h b M p r : ℕ} (hr : 0 < r) (hh : 0 < h)
    (hcost : 2^(p*n)*h^r ≤ (M*(h+b))^r) :
    ((2:ℝ)^n)^((p:ℝ)/r) ≤ Lifts.budget h b M := by
  have he : Lifts.budget h b M = ((M:ℝ)*(h+b:ℝ))/(h:ℝ) := by
    unfold Lifts.budget
    field_simp
  rw [he,le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ hr.ne' (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast,← pow_mul,Nat.mul_comm n p]
  exact_mod_cast hcost

theorem cost_law (upper : UniversalUpper) {mode : Mode} (test : FiniteTest mode)
    {g a : ℝ} (hg : g < gamma) (ha : beta < a) :
    ∃ n₀, ∀ n ≥ n₀, ∀ q : ℕ, 0 < q →
      ((2:ℝ)^n)^g ≤ sInf (prices mode n q) ∧
      sInf (prices mode n q) ≤ (rank (family n):ℝ) ∧
      (rank (family n):ℝ) ≤ ((2:ℝ)^n)^a := by
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn (max_lt hg (by unfold gamma; positivity : 0 < gamma))
  have hp : 0 < (w:ℝ) := (le_max_right _ _).trans_lt hw
  have hn : 0 < w.num := Rat.num_pos.mpr (by exact_mod_cast hp)
  have he : (w:ℝ) = (w.num.toNat:ℝ) / w.den := by
    rw [Rat.cast_def,← Int.cast_natCast w.num.toNat,Int.toNat_of_nonneg hn.le]
  rw [he] at hw hw'
  have hu : 0 < w.num.toNat := by omega
  obtain ⟨m,hm⟩ := theorem_2_4 upper test (below_of_real hu w.den_pos hw') ha
  refine ⟨m,?_⟩
  intro n h q hq
  obtain ⟨_,hr,hc⟩ := hm n h
  obtain ⟨hex,hlo⟩ := hc q hq
  have hi : (rank (family n):ℝ) ∈ prices mode n q := ⟨0,_,hex,by simp [Lifts.budget]⟩
  have hl : ∀ x ∈ prices mode n q, ((2:ℝ)^n)^g ≤ x := by
    rintro _ ⟨b,M,hM,rfl⟩
    refine le_trans ?_ (clear_budget w.den_pos (by omega) (hlo b M hM))
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
      ((le_max_left _ _).trans hw.le)
  exact ⟨le_csInf ⟨_,hi⟩ hl,csInf_le ⟨_,hl⟩ hi,hr⟩

/-- The parameter t is twice the accuracy exponent. The grid denominator b
may be arbitrarily large. Every even integer modulus is covered at once. -/
theorem error_law (upper : UniversalUpper) {mode : Mode} (test : FiniteTest mode)
    {g c : ℝ} (hg : g < gamma) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w t b M : ℕ, 2 ≤ w → 2 ∣ w → c*n ≤ (t:ℝ) →
      Reading mode (family n) w t b M → ((2:ℝ)^n)^g ≤ Lifts.budget t (2*b) M := by
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn (max_lt hg (by unfold gamma; positivity : 0 < gamma))
  have hp : 0 < (w:ℝ) := (le_max_right _ _).trans_lt hw
  have hn : 0 < w.num := Rat.num_pos.mpr (by exact_mod_cast hp)
  have he : (w:ℝ) = (w.num.toNat:ℝ) / w.den := by
    rw [Rat.cast_def,← Int.cast_natCast w.num.toNat,Int.toNat_of_nonneg hn.le]
  rw [he] at hw hw'
  have hu : 0 < w.num.toNat := by omega
  obtain ⟨d,hd⟩ := exists_nat_gt (1/c)
  have hd' : 0 < d := by exact_mod_cast (lt_trans (by positivity) hd : (0:ℝ) < d)
  obtain ⟨m,hm⟩ := lower_general upper test (below_of_real hu w.den_pos hw') hd'
  refine ⟨m+1,?_⟩
  intro n h a t b M ha hw2 ht hr
  have hpos : 0 < n := by omega
  have ht' : 0 < t := by exact_mod_cast (lt_of_lt_of_le (by positivity) ht : (0:ℝ) < t)
  have hnt : n ≤ d*t := by
    have hle := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hd).le (Nat.cast_nonneg (α:=ℝ) n)
    rw [one_mul,mul_assoc] at hle
    exact_mod_cast hle.trans (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ d))
  have hcost := hm n (by omega) a t b M ha hw2 ht' hnt hr
  unfold Budget at hcost
  refine le_trans ?_ (clear_budget w.den_pos ht' (n:=n) (p:=w.num.toNat) hcost)
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    ((le_max_left _ _).trans hw.le)

end TensorLimits.Controlled
