import Reconstruction

/-! Reconstruction from any unbounded set of integer ratio indices.
Adapted from Ali Reza Motavalli's Reconstruction and Second modules.
The source formulas here use arbitrary available indices, not the
quadratic arithmetic identities for obtaining them from triangle products.
Formal development assisted by Astra (OpenAI Codex). -/
open Real Filter
open scoped ComplexOrder Topology
noncomputable section
namespace Zohre.Recover.Unbounded

/-- A sampling rule indexed by a lower bound on the exponent. -/
class Rows where
  index : ℕ → ℕ
  large : ∀ r, r+2 ≤ index r

variable [route : Rows]

def index (r : ℕ) := Rows.index r
lemma large (r : ℕ) : r+2 ≤ index r := Rows.large r
lemma admissible (r : ℕ) : 2 ≤ index r := by have := large r; omega

def observed (r : ℕ) := -log (pr (index r))
def exponent (r : ℕ) := index r - 2
def monomial (r i : ℕ) : ℝ := (node i ^ exponent r)⁻¹

lemma leakSparse (n i : ℕ) (hi : n < i) (a e B : ℝ) (hB : |a| ≤ B) (he : 0 < e) :
    |(a * node n ^ exponent (chooseRow n B e)) * monomial (chooseRow n B e) i| ≤ e := by
  let r := chooseRow n B e
  have hx := node_pos n
  have hy := node_pos i
  have hr : node n * |a| ≤ (exponent r : ℝ) * e := by
    apply (div_le_iff₀ he).mp
    have hi' : r ≤ exponent r := by
      unfold exponent
      have := large r
      omega
    refine le_trans (b := node n * |B| / e) ?_ ((Nat.le_ceil _).trans (Nat.cast_le.mpr hi'))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB.trans (le_abs_self B)) hx.le) he.le
  have hb : 1 + (node n)⁻¹ ≤ node i / node n := by
    rw [le_div_iff₀ hx,add_mul,inv_mul_cancel₀ hx.ne',one_mul]
    have : (n:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show n+1 ≤ i from hi)
    unfold node; linarith
  have hp : (exponent r : ℝ) * (node n)⁻¹ ≤ (node i / node n)^exponent r := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb (exponent r))
    have := one_add_mul_le_pow (show -2 ≤ (node n)⁻¹ by linarith [inv_pos.mpr hx]) (exponent r)
    linarith
  have ha : |a| ≤ (node i / node n)^exponent r * e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp he.le)
    field_simp
    nlinarith
  change |a * node n ^ exponent r * (node i ^ exponent r)⁻¹| ≤ e
  rw [mul_assoc, ← div_eq_mul_inv, ← div_pow, ← inv_div, inv_pow, ← div_eq_mul_inv,
    abs_div, abs_of_pos (by positivity : 0 < (node i / node n)^exponent r)]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])

/-- Descending elimination. The last pivot does not disturb earlier
(surviving lower index) data, because its contribution is subtracted. -/
def fitSparse : ℕ → (ℕ → ℝ) → ℝ → ℝ → Form
  | 0, _, _, _ => .lit 0
  | n+1, f, e, B =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ exponent r
    .add (.scale c (.read r)) (fitSparse n (fun i => f i - c*monomial r i) (e/2) (B+B*node n ^ exponent r))

lemma fit_errorSparse (n : ℕ) (f : ℕ → ℝ) (e B : ℝ) (he : 0 < e) (hB : ∀ j, |f j| ≤ B) (i : ℕ) :
    |(fitSparse n f e B).run (fun r => monomial r i) - cut n f i| ≤ e := by
  induction n generalizing f e B with
  | zero => simpa [fitSparse,Form.run,cut] using he.le
  | succ n ih =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ exponent r
    let g := fun j => f j - c*monomial r j
    have hg (j : ℕ) : |g j| ≤ B + B * node n ^ exponent r := by
      apply (abs_sub _ _).trans
      refine add_le_add (hB j) ?_
      have hn := node_pos n
      have hj : 1 ≤ node j := by unfold node; linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hl : |monomial r j| ≤ 1 := by
        have hp := one_le_pow₀ hj (n:=exponent r)
        rw [monomial,abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ hp
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) hl).trans ?_
      rw [show c = f n * node n ^ exponent r from rfl,abs_mul,abs_of_pos (by positivity : 0 < node n ^ exponent r)]
      exact mul_le_mul_of_nonneg_right (hB n) (by positivity)
    have hi := ih g (e/2) _ (by positivity) hg
    have step : |c*monomial r i + cut n g i - cut (n+1) f i| ≤ e/2 := by
      rcases lt_trichotomy i n with h|h|h
      · simp [cut,h,Nat.lt_succ_of_lt h,g]; linarith
      · subst i
        have hn := node_pos n
        simp [cut,c,monomial,(ne_of_gt hn)]; linarith
      · simp only [cut, ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_lt.mpr (show n+1 ≤ i from h)),add_zero,sub_zero]
        exact leakSparse n i h (f n) (e/2) B (hB n) (by positivity)
    change |c * monomial r i + (fitSparse n g (e/2) (B+B*node n ^ exponent r)).run (fun r => monomial r i) - cut (n+1) f i| ≤ e
    rw [abs_le] at *
    constructor <;> linarith
lemma sample_sumSparse (r : ℕ) :
    HasSum (fun i => mass i * monomial r i) (observed r) := by
  let n := index r
  have hn : 2 ≤ n := admissible r
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h : observed r = lnZ n - lnZ (n+1) := by
    have hp' := congrArg norm (pr_eq n hn)
    have pos : 0 < pr n := Complex.zero_lt_real.mp ((pr_eq n hn).symm ▸ ppos n hn)
    have h1 := Complex.pos_iff.mp (zpos n hn)
    have h2 := Complex.pos_iff.mp (zpos (n+1) (by omega))
    rw [Complex.norm_of_nonneg pos.le,pval,← Nat.cast_succ,norm_div,
      norm_re (zpos n hn),norm_re (zpos (n+1) (by omega))] at hp'
    change -log (pr n) = _
    rw [hp', log_div h2.1.ne' h1.1.ne', neg_sub,lnZ,lnZ, ← Nat.cast_succ]
    simp
  rw [h]
  apply ((terms hn').sub (terms (s:=(n:ℝ)+1) (by linarith))).congr_fun
  intro i
  rw [mass_eq,monomial,term_mul (n:ℝ),term_mul ((n:ℝ)+1)]
  have ha : (2:ℝ)-n = -(exponent r:ℝ) := by
    unfold exponent
    change (2:ℝ)-n = -((↑(n-2):ℝ))
    rw [Nat.cast_sub hn]; norm_num
  rw [show (2:ℝ)-((n:ℝ)+1) = 2-n-1 by ring, Real.rpow_sub (node_pos _) (2-(n:ℝ)) 1,
    Real.rpow_one,ha,Real.rpow_neg (node_pos i).le,Real.rpow_natCast]
  have hn0 := node_pos i
  field_simp

lemma fit_sumSparse (n : ℕ) (f : ℕ → ℝ) (e B : ℝ) :
    HasSum (fun i => mass i * (fitSparse n f e B).run (fun r => monomial r i))
      ((fitSparse n f e B).run observed) := by
  induction n generalizing f e B with
  | zero => simp [fitSparse,Form.run]
  | succ n ih =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ exponent r
    have h := ((sample_sumSparse r).mul_left c).add (ih (fun i => f i-c*monomial r i) (e/2) (B+B*node n ^ exponent r))
    apply h.congr_fun
    intro i
    simp only [fitSparse,Form.run,c,r]
    ring

def predictSparse (s e : ℝ) := fitSparse ⌈4/e⌉₊ (kernel s) (e/2) 1

theorem predict_errorSparse (s e : ℝ) (hs : 3 ≤ s) (he : 0 < e) :
    |(predictSparse s e).run observed - lnZ s| ≤ e := by
  let n := ⌈4/e⌉₊
  have ha := (fit_sumSparse n (kernel s) (e/2) 1).sub (kernel_sum s hs)
  have hu := mass_sum.mul_right e
  have hh : ∀ i, |mass i * (predictSparse s e).run (fun r => monomial r i) - mass i * kernel s i|
      ≤ mass i * e := by
    intro i
    rw [← mul_sub, abs_mul, abs_of_nonneg (mass_nn i)]
    apply mul_le_mul_of_nonneg_left _ (mass_nn i)
    have h := fit_errorSparse n (kernel s) (e/2) 1 (by positivity) (fun j =>
      (kernel_bound s hs j).trans ((div_le_one (node_pos j)).mpr (by unfold node; simp))) i
    change |(fitSparse n (kernel s) (e/2) 1).run _ - kernel s i| ≤ e
    by_cases hj : i < n
    · rw [cut,ite_eq_left hj] at h
      exact h.trans (by linarith)
    rw [cut,ite_eq_right hj,sub_zero] at h
    have hp : 4/e ≤ node i := by
      have hb := Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_gt hj)
      unfold node
      exact (Nat.le_ceil _).trans (by change (n:ℝ) ≤ _; linarith)
    have ht : 2 / node i ≤ e/2 := by
      rw [div_le_iff₀ (node_pos i)]
      nlinarith [(div_le_iff₀ he).mp hp]
    exact (abs_sub _ _).trans ((add_le_add h ((kernel_bound s hs i).trans ht)).trans (by linarith))
  have hle : (lnZ 2-lnZ 3)*e ≤ e := mul_le_of_le_one_left he.le mass_bound
  apply abs_le.mpr
  exact ⟨(neg_le_neg hle).trans (hasSum_le (fun i => (abs_le.mp (hh i)).1) hu.neg ha),
    (hasSum_le (fun i => (abs_le.mp (hh i)).2) ha hu).trans hle⟩
def datumSparse (r : ℕ) (p : Nat.Primes) := -log (primeTerm (index r) p)
def finiteSampleSparse (N r : ℕ) := ∑ p ∈ primesTo N, datumSparse r p

lemma term_boundsSparse (r : ℕ) (p : Nat.Primes) :
    1/2 ≤ primeTerm (index r) p ∧ primeTerm (index r) p ≤ 1 ∧ pf p ≤ primeTerm (index r) p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have hq : 0 < (p:ℝ) := by linarith
  have hn : 2 ≤ index r := admissible r
  have hg : (p:ℝ)^2 + p + 1 ≤ ∑ i ∈ Finset.range (index r+1), (p:ℝ)^i := by
    refine le_trans (b:= ∑ i ∈ Finset.range (2+1), (p:ℝ)^i) ?_ ?_
    · simp [Finset.sum_range_succ]; linarith
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => by positivity)
  have hh : primeFactor p ≤ primeTerm (index r) p :=
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hg) _
  have hs : 1/2 ≤ primeFactor p := by
    rw [primeFactor,le_sub_comm]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by nlinarith :
      2 ≤ (p:ℝ)^2+p+1)).trans (by norm_num)
  exact ⟨hs.trans hh,sub_le_self _ (by positivity),
    (show (primeFactor p)^2 ≤ primeFactor p by nlinarith [(p_bounds p).2]).trans hh⟩

lemma datum_boundsSparse (r : ℕ) (p : Nat.Primes) : 0 ≤ datumSparse r p ∧ datumSparse r p ≤ 2*(1-pf p) := by
  obtain ⟨lo,hi,hp⟩ := term_boundsSparse r p
  have ht : 0 < primeTerm (index r) p := by linarith
  have hu : (primeTerm (index r) p)⁻¹ ≤ 2*(1-primeTerm (index r) p)+1 := by
    rw [← one_div,div_le_iff₀ ht]; nlinarith
  unfold datumSparse
  constructor
  · exact neg_nonneg.mpr (log_nonpos ht.le hi)
  · linarith [one_sub_inv_le_log_of_pos ht]

lemma datum_sumSparse (r : ℕ) : HasSum (datumSparse r) (observed r) := by
  have hn : 2 ≤ index r := admissible r
  have h := (prime_eval _ hn).log (norm_ne_zero_iff.mpr (ppos _ hn).ne')
  change HasSum _ (-log (pr (index r)))
  rw [pr,(prime_eval _ hn).tprod_eq]
  apply h.neg.congr'
  filter_upwards with s
  simp only [datumSparse,Finset.sum_neg_distrib]
  rw [Real.log_prod (fun p _ => (show 0 < primeTerm (index r) p by linarith [(term_boundsSparse r p).1]).ne')]

theorem prime_errorSparse (N : ℕ) (hN : 0 < N) (r : ℕ) :
    |finiteSampleSparse N r - observed r| ≤ 4 / (N:ℝ) := by
  classical
  rw [abs_sub_comm]
  apply le_of_tendsto ((Tendsto.sub_const (datum_sumSparse r) (finiteSampleSparse N r)).abs)
  filter_upwards [eventually_ge_atTop (primesTo N)] with s hs
  rw [finiteSampleSparse, ← Finset.sum_sdiff hs,add_sub_cancel_right,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => (datum_boundsSparse r i).1)]
  refine (Finset.sum_le_sum (fun i _ => (datum_boundsSparse r i).2)).trans ?_
  rw [← Finset.mul_sum,show (4:ℝ)/(N:ℝ) = 2*(2/(N:ℝ)) by ring]
  apply mul_le_mul_of_nonneg_left (prime_tail N hN _ ?_) (by norm_num)
  intro p hp
  have h := (Finset.mem_sdiff.mp hp).2
  simp [primesTo] at h
  exact h.le


def replaceRead (r : ℕ) (e : ℝ) : Form :=
  .add (if ind r = 2 then .lit (evenLog 2) else predictSparse (ind r) (e/2))
    (.scale (-1) (predictSparse ((ind r:ℝ)+1) (e/2)))

lemma replace_error (r : ℕ) (e : ℝ) (he : 0 < e) :
    |(replaceRead r e).run observed - sample r| ≤ e := by
  let n := ind r
  have hn : 2 ≤ n := by unfold n ind; nlinarith [Nat.zero_le r]
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h : sample r = lnZ n - lnZ (n+1) := by
    have hp' := congrArg norm (pr_eq n hn)
    have pos : 0 < pr n := Complex.zero_lt_real.mp ((pr_eq n hn).symm ▸ ppos n hn)
    have h1 := Complex.pos_iff.mp (zpos n hn)
    have h2 := Complex.pos_iff.mp (zpos (n+1) (by omega))
    rw [Complex.norm_of_nonneg pos.le,pval,← Nat.cast_succ,norm_div,
      norm_re (zpos n hn),norm_re (zpos (n+1) (by omega))] at hp'
    change -log (pr n) = _
    rw [hp', log_div h2.1.ne' h1.1.ne', neg_sub,lnZ,lnZ, ← Nat.cast_succ]
    simp
  have h₁ : |(if n = 2 then Form.lit (evenLog 2) else predictSparse n (e/2)).run observed - lnZ n| ≤ e/2 := by
    split
    · rename_i hx
      rw [hx,Form.run, evenLog_correct 2 (by decide) (by decide),sub_self,abs_zero]
      positivity
    · exact predict_errorSparse n _ (by exact_mod_cast (show 3 ≤ n by omega)) (by positivity)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := predict_errorSparse (n+1) (e/2) (by linarith) (by positivity)
  rw [h,replaceRead, Form.run, Form.run]
  dsimp [n] at h₁ h₂ ⊢
  rw [abs_le] at *
  constructor <;> linarith

def translate (e : ℝ) : Form → Form
  | .lit c => .lit c
  | .read r => replaceRead r e
  | .add a b => .add (translate (e/2) a) (translate (e/2) b)
  | .scale c a => .scale c (translate (e/(|c|+1)) a)

lemma translate_error (f : Form) (e : ℝ) (he : 0 < e) :
    |(translate e f).run observed - f.run sample| ≤ e := by
  induction f generalizing e with
  | lit c => simp [translate, Form.run,he.le]
  | read r => exact replace_error r e he
  | add a b ha hb =>
    rw [translate, Form.run, Form.run, add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (ha (e/2) (by positivity))
      (hb (e/2) (by positivity))).trans (by linarith))
  | scale c a ha =>
    rw [translate, Form.run, Form.run, ← mul_sub, abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (ha (e/(|c|+1)) (by positivity)) (abs_nonneg _))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

def readoutSparse (k M j : ℕ) := translate (1/16) (readout k M j)
def valuesSparse (p : ℕ → ℝ) (k M j : ℕ) := (readoutSparse k M j).run p
def ReadySparse (k M : ℕ) (cut : ℕ → ℕ) (v : ℕ → ℝ) :=
  ∀ j, j ≤ M^2 → 0 < cut j ∧ 128*(readoutSparse k M j).cost ≤ (cut j:ℝ) ∧
    |v j - valuesSparse (finiteSampleSparse (cut j)) k M j| ≤ 1/32

lemma readySparse_accurate {k M : ℕ} {c : ℕ → ℕ} {v : ℕ → ℝ}
    (h : ReadySparse k M c v) : Accurate k M v := by
  intro j hj
  obtain ⟨hc,hl,hr⟩ := h j hj
  have hp : (0:ℝ) < c j := by exact_mod_cast hc
  have hq : |valuesSparse (finiteSampleSparse (c j)) k M j - valuesSparse observed k M j| ≤ 1/32 := by
    refine ((readoutSparse k M j).stable _ _ _ (by positivity) (prime_errorSparse (c j) hc)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  have ht : |valuesSparse observed k M j - scan sample k M j| ≤ 1/16 :=
    translate_error (readout k M j) _ (by norm_num)
  rw [abs_le] at *
  constructor <;> linarith

def cutSparse (k M j : ℕ) : ℕ := ⌈128*(readoutSparse k M j).cost⌉₊ + 1
def finiteValuesSparse (k M j : ℕ) := valuesSparse (finiteSampleSparse (cutSparse k M j)) k M j

lemma defaultSparse (k M : ℕ) : ReadySparse k M (cutSparse k M) (finiteValuesSparse k M) := by
  intro j _
  refine ⟨Nat.succ_pos _,?_,by unfold finiteValuesSparse; simp⟩
  rw [cutSparse,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

def Recovery : Prop :=
  (∀ N : ℕ, 0 < N → ∀ r, |finiteSampleSparse N r - observed r| ≤ 4/(N:ℝ)) ∧
  (∀ k M j, |valuesSparse observed k M j - scan sample k M j| ≤ 1/16) ∧
  ∀ k t, Ranked k t →
    (∀ M : ℕ, 1 ≤ M → ∀ c v, ReadySparse k M c v →
      (t+1 ≤ M → (passes k M v).Nonempty) ∧
      ((passes k M v).Nonempty → |decode k M v - t| ≤ 2 / (M:ℝ))) ∧
    ∀ w : ℕ → ℕ → ℝ, (∀ M, w M = valuesSparse observed k M ∨ w M = finiteValuesSparse k M) →
      Tendsto (fun M => decode k M (w M)) atTop (𝓝 t) ∧
      ∀ M : ℕ, 1 ≤ M →
        (t+1 ≤ M → (passes k M (w M)).Nonempty) ∧
        ((passes k M (w M)).Nonempty → |decode k M (w M) - t| ≤ 2 / (M:ℝ))

theorem reconstruct (rh : RiemannHypothesis) : Recovery := by
  have ht (k M j : ℕ) : |valuesSparse observed k M j - scan sample k M j| ≤ 1/16 :=
    translate_error (readout k M j) _ (by norm_num)
  refine ⟨prime_errorSparse,ht,?_⟩
  intro k t h
  constructor
  · intro M hm c v hv
    exact ⟨complete rh h hm (readySparse_accurate hv),certify rh h hm (readySparse_accurate hv)⟩
  intro w hw
  have good (M : ℕ) : Accurate k M (w M) := by
    rcases hw M with h|h <;> rw [h]
    · exact fun j _ => (ht k M j).trans (by norm_num)
    · exact readySparse_accurate (defaultSparse k M)
  refine ⟨?_,fun M hm => ⟨complete rh h hm (good M),certify rh h hm (good M)⟩⟩
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (t+1)), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (2/e))] with M hm hm' hb
  rw [Real.dist_eq]
  exact (certify rh h hm (good M) (complete rh h hm (good M) hm')).trans_lt
    ((div_lt_comm₀ (by exact_mod_cast hm) he).mpr hb)


end Zohre.Recover.Unbounded

namespace Zohre.Recover.Unbounded
/-- For each unbounded input set, the selected ratios are available, and
the reconstruction, including its finite trial and error bounds, applies. -/
theorem from_unbounded (S : Set ℕ) (hun : ∀ m : ℕ, ∃ n ∈ S, m ≤ n)
    (rh : RiemannHypothesis) :
    ∃ R : Rows, (∀ r, R.index r ∈ S) ∧ @Recovery R := by
  choose f hf h using fun r : ℕ => hun (r+2)
  let R : Rows := ⟨f,h⟩
  exact ⟨R,hf,reconstruct rh⟩

/-- The first adequate element of an enumeration exists for every pivot.
No bound on how quickly the enumeration grows is required. -/
theorem from_enumeration (a : ℕ → ℕ) (hun : ∀ m : ℕ, ∃ i, m ≤ a i)
    (rh : RiemannHypothesis) :
    ∃ (pos : ℕ → ℕ) (R : Rows), (∀ r, R.index r = a (pos r)) ∧
      (∀ r i, i < pos r → a i < r+2) ∧ @Recovery R := by
  let pos := fun r : ℕ => Nat.find (hun (r+2))
  let R : Rows := ⟨fun r => a (pos r), fun r => Nat.find_spec (hun (r+2))⟩
  refine ⟨pos, R, fun _ => rfl, ?_, reconstruct rh⟩
  intro r i hi
  exact lt_of_not_ge (Nat.find_min (hun (r+2)) hi)

#print axioms large
#print axioms admissible
#print axioms leakSparse
#print axioms fit_errorSparse
#print axioms sample_sumSparse
#print axioms fit_sumSparse
#print axioms predict_errorSparse
#print axioms term_boundsSparse
#print axioms datum_boundsSparse
#print axioms datum_sumSparse
#print axioms prime_errorSparse
#print axioms replace_error
#print axioms translate_error
#print axioms readySparse_accurate
#print axioms defaultSparse
#print axioms reconstruct
#print axioms from_unbounded
#print axioms from_enumeration
end Zohre.Recover.Unbounded
end
