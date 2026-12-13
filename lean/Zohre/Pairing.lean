import Zohre.Analytic

/-!
Combine the genus-one factor at s with its value at 1-s and normalise
at 1. This first works on the entire divisor, before any real zeros
have been excluded. It provides a way to exclude such zeros directly.
-/
open Complex Complex.Hadamard Filter Set
open scoped Topology
noncomputable section
namespace Zohre

def weier (s : ℂ) (p : Zero) := weierstrassFactor 1 (s / point p)
def pair (s : ℂ) (p : Zero) := 1 + s*(s-1)/(point p*(1-point p))

theorem weier_eq (s : ℂ) (p : Zero) :
    weier s p = (1 - s / point p) * exp (s / point p) := by
  simp [weier, weierstrassFactor_def, partialLogSum, logTaylor, Finset.sum_range_succ, point]

theorem pair_shift (s : ℂ) (p : Zero) :
    pair s p = shift (rotate (point p)) (4*s*(s-1)) := by
  have h0 : point p ≠ 0 := p.property
  have h1 : 1 - point p ≠ 0 := sub_ne_zero.mpr (point_ne_one p).symm
  rw [pair, shift, rotate_base]
  field_simp

theorem canonical :
    ∃ c : ℂ, ∀ s : ℂ, HasProd (weier s) (X s * exp (-(c*s))) := by
  obtain ⟨P,hdeg,fac⟩ := riemannXi_hadamard_factorization_no_monomial
  have hpoly (z : ℂ) : Polynomial.eval z P = P.coeff 1*z + P.coeff 0 := by
    conv => lhs; rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg]
    simp
  have hzero := fac 0
  rw [riemannXi_zero, divisorCanonicalProduct_zero, mul_one, hpoly, mul_zero, zero_add] at hzero
  refine ⟨P.coeff 1, fun s => ?_⟩
  have ht := (hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ 1 riemannXi
    summable_riemannXi_divisorZeroIndex₀_norm_inv_sq).hasProd (mem_univ s)
  have ha : X s * exp (-(P.coeff 1 * s)) = divisorCanonicalProduct 1 riemannXi univ s := by
    rw [X, fac, hpoly, exp_add, ← hzero, exp_neg]
    field_simp
  rw [ha]
  exact ht

theorem cquotient {ι : Type*} {f g : ι → ℂ} {a b : ℂ}
    (hf : HasProd f a) (hg : HasProd g b) (hb : b ≠ 0) :
    HasProd (fun i => f i / g i) (a / b) := by
  unfold HasProd at *
  simpa only [Finset.prod_div_distrib, Pi.div_def] using hf.div hg hb

theorem all_pairs (s : ℂ) : HasProd (pair s) (X s ^ 2) := by
  obtain ⟨c,h⟩ := canonical
  have hu := h 1
  rw [X_one, one_mul, mul_one] at hu
  have ht := cquotient ((h s).mul (h (1-s))) hu (exp_ne_zero _)
  rw [X_symm, mul_mul_mul_comm, ← exp_add, show -(c*s) + -(c*(1-s)) = -c by ring,
    mul_div_cancel_right₀ _ (exp_ne_zero _), ← pow_two] at ht
  apply ht.congr_fun
  intro p
  have h0 : point p ≠ 0 := p.property
  have h1 : 1-point p ≠ 0 := sub_ne_zero.mpr (point_ne_one p).symm
  have ht1 : 1 - 1/point p ≠ 0 := sub_ne_zero.mpr fun h' =>
    point_ne_one p (by simpa using (eq_div_iff h0).mp h')
  rw [weier_eq, weier_eq, weier_eq, mul_mul_mul_comm,
    ← exp_add, show s/point p + (1-s)/point p = 1/point p by ring, pair]
  rw [mul_div_mul_right _ _ (exp_ne_zero _)]
  rw [eq_div_iff ht1]
  field_simp
  ring

theorem nonreal (p : Zero) : (point p).im ≠ 0 := by
  have ht := (all_pairs 2).norm
  rw [X_two, norm_pow, norm_div, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at ht
  have h (q : Zero) : 1 + 2/(1+(point q).im^2) < ‖pair 2 q‖ := by
    rw [pair_shift, show 4*(2:ℂ)*(2-1)=8 by norm_num]
    exact localLower _ (strip_rot q)
  have hb : ∀ q : Zero, 1 ≤ ‖pair 2 q‖ :=
    fun q => le_trans (le_add_of_nonneg_right (by positivity)) (h q).le
  have hg := (h p).trans_le (oneFactor ht hb p)
  intro he
  rw [he] at hg
  norm_num at hg
  nlinarith [Real.pi_lt_d4, Real.pi_pos]

abbrev Upper := {p : Zero // 0 < (point p).im}
def rho (i : Upper) := point i.val

theorem zeros : ZeroList rho where
  root i := zeta_zero_of_xi (root_xi i.val)
  upper i := i.property
  strip i := strip i.val
  covers s hs hn h1 := by
    have h0 : s ≠ 0 := by rintro rfl; norm_num [riemannZeta_zero] at hs
    let p : Zero := ⟨⟨s, ⟨0,(mult_pos s).mpr (xi_of_zeta hs hn h1)⟩⟩, h0⟩
    rcases lt_or_gt_of_ne (nonreal p) with h|h
    · have hf : 0 < (point (reflect p)).im := by simp [h]
      refine ⟨⟨reflect p,hf⟩,Or.inr ?_⟩
      change point p = 1 - point (reflect p)
      simp
    · exact ⟨⟨p,h⟩,Or.inl rfl⟩

def join : Upper × Bool → Zero
  | (i,true) => i.val
  | (i,false) => reflect i.val

theorem join_bijective : Function.Bijective join := by
  have hneg (i : Upper) : (point (reflect i.val)).im < 0 := by
    simpa using i.property
  constructor
  · rintro ⟨i, b⟩ ⟨j,c⟩ e
    cases b <;> cases c <;> simp only [join] at e
    · have h := congrArg reflect e
      simp only [reflect_twice] at h
      rw [Subtype.ext h]
    · exact False.elim ((not_lt_of_ge j.property.le) (e ▸ hneg i))
    · exact False.elim ((not_lt_of_ge i.property.le) (e.symm ▸ hneg j))
    · rw [Subtype.ext e]
  · intro p
    rcases lt_or_gt_of_ne (nonreal p) with h|h
    · exact ⟨(⟨reflect p,by simp [h]⟩,false),reflect_twice p⟩
    · exact ⟨(⟨p,h⟩,true),rfl⟩

theorem group_pairs {f : Zero → ℂ} {x : ℂ} (h : HasProd f x) :
    HasProd (fun i : Upper => f i.val * f (reflect i.val)) x := by
  have he := (Equiv.ofBijective join join_bijective).hasProd_iff.mpr h
  apply he.prod_fiberwise
  intro i
  simpa only [Fintype.prod_bool, Function.comp_apply, Equiv.ofBijective_apply, join]
    using (hasProd_fintype (fun b => (f ∘ Equiv.ofBijective join join_bijective) (i,b)))

end Zohre
