import Zohre.Factorisation
import Zohre.Families
import Zohre.Laurent
import Mathlib.Algebra.Field.GeomSum

/-! Actual infinite products in Theorem 2, evaluated by Euler and the
paired factorisation. The weights are computed on the evaluated values. -/
open Complex
open scoped ComplexOrder
noncomputable section
namespace Zohre
open Laurent Families

def primeTerm (n : ℕ) (p : Nat.Primes) : ℝ :=
  1 - 1 / ∑ k ∈ Finset.range (n+1), (p:ℝ)^k

def pval (n : ℕ) : ℂ := riemannZeta ((n:ℂ) + 1) / riemannZeta n
def pr (n : ℕ) : ℝ := ∏' p, primeTerm n p

lemma zpos (n : ℕ) (hn : 2 ≤ n) : 0 < riemannZeta (n:ℂ) := by
  simpa using riemannZeta_pos_of_one_lt (x := (n:ℝ)) (by exact_mod_cast (show 1<n by omega))

lemma ppos (n : ℕ) (hn : 2 ≤ n) : 0 < pval n := by
  rw [pval, ← Nat.cast_succ]
  exact div_pos (zpos _ (by omega)) (zpos _ hn)

lemma pos_local (p : Nat.Primes) (m : ℕ) (hm : 0 < m) :
    1 < (p:ℝ)^m :=
  one_lt_pow₀ (by exact_mod_cast p.property.one_lt) hm.ne'

lemma local_pow_norm (p : Nat.Primes) (m : ℕ) (hm : 0 < m) :
    ‖(1 - ((p:ℂ)^m)⁻¹)⁻¹‖ = (1 - ((p:ℝ)^m)⁻¹)⁻¹ := by
  have hg : 0 ≤ (1 - ((p:ℝ)^m)⁻¹)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (pos_local p m hm).le))
  simpa only [ofReal_inv,ofReal_sub,ofReal_one,ofReal_pow,ofReal_natCast] using
    Complex.norm_of_nonneg hg

theorem prime_eval (n : ℕ) (hn : 2 ≤ n) : HasProd (primeTerm n) ‖pval n‖ := by
  have h (m : ℕ) (hm : 2 ≤ m) := (riemannZeta_eulerProduct_hasProd (s := m)
    (by rw [natCast_re]; exact_mod_cast (show 1 < m by omega))).norm
  rw [pval, ← Nat.cast_succ, norm_div]
  apply (quotient (h (n+1) (by omega)) (h n hn) (norm_ne_zero_iff.mpr (zpos n hn).ne')).congr_fun
  intro p
  simp only [cpow_neg,cpow_natCast,local_pow_norm p n (by omega),
    local_pow_norm p (n+1) (by omega)]
  have hp : 1 < (p:ℝ) := by exact_mod_cast p.property.one_lt
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (p:ℝ)^n-1 ≠ 0 := sub_ne_zero.mpr (pos_local p n (by omega)).ne'
  have h3 : (p:ℝ)^n * (p:ℝ)-1 ≠ 0 := by
    rw [← pow_succ]; exact sub_ne_zero.mpr (pos_local p _ (by omega)).ne'
  rw [primeTerm, geom_sum_eq hp.ne',pow_succ]
  field_simp
  ring

theorem pr_eq (n : ℕ) (hn : 2 ≤ n) : (pr n : ℂ) = pval n := by
  rw [pr, (prime_eval n hn).tprod_eq, Complex.norm_of_nonneg' (ppos n hn).le]

def q (n : ℕ) : ℂ := (2*(n:ℂ)-1)^2
def zeroTerm (a b : ℕ) (i : Upper) : ℝ :=
  ‖1 - (q b - q a)^2 / (4 * (rotate (rho i))^2 + q b)^2‖
def wval (a b c : ℕ) := X a * X c / (X b)^2
def wr (a b : ℕ) : ℝ := ∏' i, zeroTerm a b i

lemma gamma2 : Gammaℝ 2 = (Real.pi:ℂ)⁻¹ := by
  norm_num [Gammaℝ, cpow_neg_one]

lemma gamma_pos (m : ℕ) (hm : 1 ≤ m) : 0 < Gammaℝ (m:ℂ) := by
  have hπ : 0 < (Real.pi:ℂ) := by exact_mod_cast Real.pi_pos
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=1
    · subst n; simp [Gammaℝ_one]
    by_cases h' : n=2
    · subst n; rw [Nat.cast_ofNat,gamma2]; exact inv_pos.mpr hπ
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have hk : 0 < (k:ℂ) := by exact_mod_cast (show 0 < k by omega)
    rw [Nat.cast_add,Nat.cast_ofNat,Gammaℝ_add_two hk.ne']
    exact div_pos (div_pos (mul_pos (ih k (by omega) (by omega)) hk) (by norm_num)) hπ

lemma X_pos (n : ℕ) : 0 < X n := by
  by_cases h : n=0
  · subst n; simp
  by_cases h1 : n=1
  · subst n; simp
  have hn : 1 < (n:ℂ) := by exact_mod_cast (show 1 < n by omega)
  rw [X_eq (by rw [natCast_re];exact_mod_cast (show 1<n by omega))]
  exact mul_pos (mul_pos (mul_pos (zero_lt_one.trans hn) (sub_pos.mpr hn))
    (gamma_pos n (by omega))) (zpos n (by omega))

lemma wpos (a b c : ℕ) : 0 < wval a b c :=
  div_pos (mul_pos (X_pos a) (X_pos c)) (pow_pos (X_pos b) 2)

lemma pair_q (n : ℕ) (i : Upper) :
    pair n i.val = (4*(rotate (rho i))^2+q n)/base (rotate (rho i)) := by
  rw [pair_shift]
  change shift (rotate (rho i)) _ = _
  unfold shift base q
  ring

theorem zero_eval (a b c n : ℕ) (h : Progression a b c n) :
    HasProd (zeroTerm a b) ‖wval a b c‖ := by
  have hq : q a + q c = 2*q b := by
    have ee := congrArg (fun m : ℤ => (m:ℂ)) h.eqn
    unfold square at ee
    push_cast at ee
    exact ee
  have hp (m : ℕ) : HasProd (fun i : Upper => pair m i.val) (X m) := hadamard m
  have he := cquotient ((hp a).mul (hp c)) ((hp b).pow 2) (pow_ne_zero 2 (X_pos b).ne')
  apply he.norm.congr_fun
  intro i
  change ‖1 - (q b - q a)^2 / (4*(rotate (rho i))^2 + q b)^2‖ = _
  rw [pair_q,pair_q,pair_q]
  congr 1
  have hd := base_ne _ (inStrip zeros i)
  have hy : 4*(rotate (rho i))^2 + q b ≠ 0 := by
    have hh : (4*(rotate (rho i))^2 + q b).re > 0 := by
      have hi : 4*(rotate (rho i)).im^2 < 1 := inStrip zeros i
      have hb : 2 ≤ (b:ℝ) := by exact_mod_cast h.mid
      norm_num [q,pow_two,mul_re,mul_im]
      nlinarith [sq_nonneg (rotate (rho i)).re]
    intro e; rw [e, zero_re] at hh; exact lt_irrefl _ hh
  rw [show q c = 2*q b-q a by linear_combination hq]
  field_simp
  ring

theorem wr_eq {a b c n : ℕ} (h : Progression a b c n) :
    (wr a b : ℂ) = wval a b c := by
  rw [wr, (zero_eval a b c n h).tprod_eq,Complex.norm_of_nonneg' (wpos a b c).le]

end Zohre
