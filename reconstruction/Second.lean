import Reconstruction

/-! Reconstruction from the second family alone.
For j = 2r+2 its odd endpoint is n = 12(r+1)^2-1. The same descending
elimination recovers log zeta on s ≥ 3, then approximates each input to
the first reconstruction with an explicit tolerance. -/
open Real Filter
open scoped ComplexOrder Topology
noncomputable section
namespace Zohre.Recover

def ind₂ (r : ℕ) := 12*r^2+24*r+11
def mid₂ (r : ℕ) := 12*r^2+30*r+20
def right₂ (r : ℕ) := 12*r^2+36*r+26
def sample₂ (r : ℕ) := -log (pr (ind₂ r))
def expo₂ (r : ℕ) := ind₂ r - 2
def basis₂ (r i : ℕ) : ℝ := (node i ^ expo₂ r)⁻¹

lemma leak₂ (n i : ℕ) (hi : n < i) (a e B : ℝ) (hB : |a| ≤ B) (he : 0 < e) :
    |(a * node n ^ expo₂ (chooseRow n B e)) * basis₂ (chooseRow n B e) i| ≤ e := by
  let r := chooseRow n B e
  have hx := node_pos n
  have hy := node_pos i
  have hr : node n * |a| ≤ (expo₂ r : ℝ) * e := by
    apply (div_le_iff₀ he).mp
    have hi' : r ≤ expo₂ r := by
      unfold expo₂ ind₂
      have : r+2 ≤ 12*r^2+24*r+11 := by nlinarith
      omega
    refine le_trans (b := node n * |B| / e) ?_ ((Nat.le_ceil _).trans (Nat.cast_le.mpr hi'))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB.trans (le_abs_self B)) hx.le) he.le
  have hb : 1 + (node n)⁻¹ ≤ node i / node n := by
    rw [le_div_iff₀ hx,add_mul,inv_mul_cancel₀ hx.ne',one_mul]
    have : (n:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show n+1 ≤ i from hi)
    unfold node; linarith
  have hp : (expo₂ r : ℝ) * (node n)⁻¹ ≤ (node i / node n)^expo₂ r := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb (expo₂ r))
    have := one_add_mul_le_pow (show -2 ≤ (node n)⁻¹ by linarith [inv_pos.mpr hx]) (expo₂ r)
    linarith
  have ha : |a| ≤ (node i / node n)^expo₂ r * e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp he.le)
    field_simp
    nlinarith
  change |a * node n ^ expo₂ r * (node i ^ expo₂ r)⁻¹| ≤ e
  rw [mul_assoc, ← div_eq_mul_inv, ← div_pow, ← inv_div, inv_pow, ← div_eq_mul_inv,
    abs_div, abs_of_pos (by positivity : 0 < (node i / node n)^expo₂ r)]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])

/-- Descending elimination. The last pivot does not disturb earlier
(surviving lower index) data, because its contribution is subtracted. -/
def fit₂ : ℕ → (ℕ → ℝ) → ℝ → ℝ → Form
  | 0, _, _, _ => .lit 0
  | n+1, f, e, B =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ expo₂ r
    .add (.scale c (.read r)) (fit₂ n (fun i => f i - c*basis₂ r i) (e/2) (B+B*node n ^ expo₂ r))

lemma fit_error₂ (n : ℕ) (f : ℕ → ℝ) (e B : ℝ) (he : 0 < e) (hB : ∀ j, |f j| ≤ B) (i : ℕ) :
    |(fit₂ n f e B).run (fun r => basis₂ r i) - cut n f i| ≤ e := by
  induction n generalizing f e B with
  | zero => simpa [fit₂,Form.run,cut] using he.le
  | succ n ih =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ expo₂ r
    let g := fun j => f j - c*basis₂ r j
    have hg (j : ℕ) : |g j| ≤ B + B * node n ^ expo₂ r := by
      apply (abs_sub _ _).trans
      refine add_le_add (hB j) ?_
      have hn := node_pos n
      have hj : 1 ≤ node j := by unfold node; linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hl : |basis₂ r j| ≤ 1 := by
        have hp := one_le_pow₀ hj (n:=expo₂ r)
        rw [basis₂,abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ hp
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) hl).trans ?_
      rw [show c = f n * node n ^ expo₂ r from rfl,abs_mul,abs_of_pos (by positivity : 0 < node n ^ expo₂ r)]
      exact mul_le_mul_of_nonneg_right (hB n) (by positivity)
    have hi := ih g (e/2) _ (by positivity) hg
    have step : |c*basis₂ r i + cut n g i - cut (n+1) f i| ≤ e/2 := by
      rcases lt_trichotomy i n with h|h|h
      · simp [cut,h,Nat.lt_succ_of_lt h,g]; linarith
      · subst i
        have hn := node_pos n
        simp [cut,c,basis₂,(ne_of_gt hn)]; linarith
      · simp only [cut, ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_lt.mpr (show n+1 ≤ i from h)),add_zero,sub_zero]
        exact leak₂ n i h (f n) (e/2) B (hB n) (by positivity)
    change |c * basis₂ r i + (fit₂ n g (e/2) (B+B*node n ^ expo₂ r)).run (fun r => basis₂ r i) - cut (n+1) f i| ≤ e
    rw [abs_le] at *
    constructor <;> linarith
lemma sample_sum₂ (r : ℕ) :
    HasSum (fun i => mass i * basis₂ r i) (sample₂ r) := by
  let n := ind₂ r
  have hn : 2 ≤ n := by unfold n ind₂; nlinarith [Nat.zero_le r]
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h : sample₂ r = lnZ n - lnZ (n+1) := by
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
  rw [mass_eq,basis₂,term_mul (n:ℝ),term_mul ((n:ℝ)+1)]
  have ha : (2:ℝ)-n = -(expo₂ r:ℝ) := by
    unfold expo₂
    change (2:ℝ)-n = -((↑(n-2):ℝ))
    rw [Nat.cast_sub hn]; norm_num
  rw [show (2:ℝ)-((n:ℝ)+1) = 2-n-1 by ring, Real.rpow_sub (node_pos _) (2-(n:ℝ)) 1,
    Real.rpow_one,ha,Real.rpow_neg (node_pos i).le,Real.rpow_natCast]
  have hn0 := node_pos i
  field_simp

lemma fit_sum₂ (n : ℕ) (f : ℕ → ℝ) (e B : ℝ) :
    HasSum (fun i => mass i * (fit₂ n f e B).run (fun r => basis₂ r i))
      ((fit₂ n f e B).run sample₂) := by
  induction n generalizing f e B with
  | zero => simp [fit₂,Form.run]
  | succ n ih =>
    let r := chooseRow n B (e/2)
    let c := f n * node n ^ expo₂ r
    have h := ((sample_sum₂ r).mul_left c).add (ih (fun i => f i-c*basis₂ r i) (e/2) (B+B*node n ^ expo₂ r))
    apply h.congr_fun
    intro i
    simp only [fit₂,Form.run,c,r]
    ring

def predict₂ (s e : ℝ) := fit₂ ⌈4/e⌉₊ (kernel s) (e/2) 1

theorem predict_error₂ (s e : ℝ) (hs : 3 ≤ s) (he : 0 < e) :
    |(predict₂ s e).run sample₂ - lnZ s| ≤ e := by
  let n := ⌈4/e⌉₊
  have ha := (fit_sum₂ n (kernel s) (e/2) 1).sub (kernel_sum s hs)
  have hu := mass_sum.mul_right e
  have hh : ∀ i, |mass i * (predict₂ s e).run (fun r => basis₂ r i) - mass i * kernel s i|
      ≤ mass i * e := by
    intro i
    rw [← mul_sub, abs_mul, abs_of_nonneg (mass_nn i)]
    apply mul_le_mul_of_nonneg_left _ (mass_nn i)
    have h := fit_error₂ n (kernel s) (e/2) 1 (by positivity) (fun j =>
      (kernel_bound s hs j).trans ((div_le_one (node_pos j)).mpr (by unfold node; simp))) i
    change |(fit₂ n (kernel s) (e/2) 1).run _ - kernel s i| ≤ e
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
def datum₂ (r : ℕ) (p : Nat.Primes) := -log (primeTerm (ind₂ r) p)
def finiteSample₂ (N r : ℕ) := ∑ p ∈ primesTo N, datum₂ r p

lemma term_bounds₂ (r : ℕ) (p : Nat.Primes) :
    1/2 ≤ primeTerm (ind₂ r) p ∧ primeTerm (ind₂ r) p ≤ 1 ∧ pf p ≤ primeTerm (ind₂ r) p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have hq : 0 < (p:ℝ) := by linarith
  have hn : 2 ≤ ind₂ r := by unfold ind₂; nlinarith [Nat.zero_le r]
  have hg : (p:ℝ)^2 + p + 1 ≤ ∑ i ∈ Finset.range (ind₂ r+1), (p:ℝ)^i := by
    refine le_trans (b:= ∑ i ∈ Finset.range (2+1), (p:ℝ)^i) ?_ ?_
    · simp [Finset.sum_range_succ]; linarith
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => by positivity)
  have hh : primeFactor p ≤ primeTerm (ind₂ r) p :=
    sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hg) _
  have hs : 1/2 ≤ primeFactor p := by
    rw [primeFactor,le_sub_comm]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by nlinarith :
      2 ≤ (p:ℝ)^2+p+1)).trans (by norm_num)
  exact ⟨hs.trans hh,sub_le_self _ (by positivity),
    (show (primeFactor p)^2 ≤ primeFactor p by nlinarith [(p_bounds p).2]).trans hh⟩

lemma datum_bounds₂ (r : ℕ) (p : Nat.Primes) : 0 ≤ datum₂ r p ∧ datum₂ r p ≤ 2*(1-pf p) := by
  obtain ⟨lo,hi,hp⟩ := term_bounds₂ r p
  have ht : 0 < primeTerm (ind₂ r) p := by linarith
  have hu : (primeTerm (ind₂ r) p)⁻¹ ≤ 2*(1-primeTerm (ind₂ r) p)+1 := by
    rw [← one_div,div_le_iff₀ ht]; nlinarith
  unfold datum₂
  constructor
  · exact neg_nonneg.mpr (log_nonpos ht.le hi)
  · linarith [one_sub_inv_le_log_of_pos ht]

lemma datum_sum₂ (r : ℕ) : HasSum (datum₂ r) (sample₂ r) := by
  have hn : 2 ≤ ind₂ r := by unfold ind₂; nlinarith [Nat.zero_le r]
  have h := (prime_eval _ hn).log (norm_ne_zero_iff.mpr (ppos _ hn).ne')
  change HasSum _ (-log (pr (ind₂ r)))
  rw [pr,(prime_eval _ hn).tprod_eq]
  apply h.neg.congr'
  filter_upwards with s
  simp only [datum₂,Finset.sum_neg_distrib]
  rw [Real.log_prod (fun p _ => (show 0 < primeTerm (ind₂ r) p by linarith [(term_bounds₂ r p).1]).ne')]

theorem prime_error₂ (N : ℕ) (hN : 0 < N) (r : ℕ) :
    |finiteSample₂ N r - sample₂ r| ≤ 4 / (N:ℝ) := by
  classical
  rw [abs_sub_comm]
  apply le_of_tendsto ((Tendsto.sub_const (datum_sum₂ r) (finiteSample₂ N r)).abs)
  filter_upwards [eventually_ge_atTop (primesTo N)] with s hs
  rw [finiteSample₂, ← Finset.sum_sdiff hs,add_sub_cancel_right,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => (datum_bounds₂ r i).1)]
  refine (Finset.sum_le_sum (fun i _ => (datum_bounds₂ r i).2)).trans ?_
  rw [← Finset.mul_sum,show (4:ℝ)/(N:ℝ) = 2*(2/(N:ℝ)) by ring]
  apply mul_le_mul_of_nonneg_left (prime_tail N hN _ ?_) (by norm_num)
  intro p hp
  have h := (Finset.mem_sdiff.mp hp).2
  simp [primesTo] at h
  exact h.le


def family₂ (r : ℕ) := wr (ind₂ r) (mid₂ r)
def familyInput₂ (data : ℕ → ℝ) (i : ℕ) :=
  log (data i) + 2*evenX (mid₂ i) - evenX (right₂ i) -
    normal (ind₂ i) - evenLog (ind₂ i + 1)

lemma second_row (r : ℕ) :
    Families.Progression (ind₂ r) (mid₂ r) (right₂ r) (ind₂ r) ∧
    Families.Second (ind₂ r) (mid₂ r) (right₂ r) (ind₂ r) := by
  let j : ℤ := 2*r+2
  have ha : (ind₂ r:ℤ) = 3*j^2-1 := by unfold ind₂ j; push_cast; ring
  have hb : (mid₂ r:ℤ) = 3*j*(j+1)+2 := by unfold mid₂ j; push_cast; ring
  have hc : (right₂ r:ℤ) = 3*(j+1)^2-1 := by unfold right₂ j; push_cast; ring
  have hj : 1 ≤ j := by unfold j; omega
  constructor
  · rw [ha,hb,hc]
    exact Families.second_progression j hj _ (Or.inl rfl)
  · refine ⟨j,hj,ha,hb,hc,Or.inl rfl,?_⟩
    unfold ind₂; push_cast; omega

lemma family_input₂ : familyInput₂ family₂ = sample₂ := by
  funext i
  have hn : 2 ≤ ind₂ i := by unfold ind₂; omega
  have hl : 3 ≤ (ind₂ i:ℝ) := by exact_mod_cast (show 3 ≤ ind₂ i by unfold ind₂; omega)
  have hb : 3 ≤ mid₂ i := by unfold mid₂; omega
  have hc : 3 ≤ right₂ i := by unfold right₂; omega
  have eq : log (family₂ i) = logX (ind₂ i) + logX (right₂ i) - 2*logX (mid₂ i) := by
    have h0 (s : ℕ) := norm_ne_zero_iff.mpr (X_pos s).ne'
    unfold family₂ wr
    rw [(zero_eval _ _ _ _ (second_row i).1).tprod_eq,wval,norm_div,norm_mul,norm_pow,
      log_div (mul_ne_zero (h0 _) (h0 _)) (pow_ne_zero 2 (h0 _)),
      log_mul (h0 _) (h0 _),log_pow]
    simp [logX]
  have hs : sample₂ i = lnZ (ind₂ i) - lnZ (ind₂ i + 1 : ℕ) := by
    have h1 := Complex.pos_iff.mp (zpos _ hn)
    have h2 := Complex.pos_iff.mp (zpos (ind₂ i + 1) (by omega))
    have hp' := congrArg norm (pr_eq _ hn)
    have hp : 0 < pr (ind₂ i) := Complex.zero_lt_real.mp ((pr_eq _ hn).symm ▸ ppos _ hn)
    rw [Complex.norm_of_nonneg hp.le,pval,← Nat.cast_succ,norm_div,
      norm_re (zpos _ hn),norm_re (zpos (ind₂ i+1) (by omega))] at hp'
    change -log (pr (ind₂ i)) = _
    rw [hp', log_div h2.1.ne' h1.1.ne', neg_sub]
    simp only [lnZ,Complex.ofReal_natCast]
  rw [familyInput₂,eq,evenX_correct _ (Or.inr hb) (by unfold mid₂; omega),
    evenX_correct _ (Or.inr hc) (by unfold right₂; omega),
    evenLog_correct _ (by omega) (by unfold ind₂; omega), logX_eq _ hl,hs]
  ring

def replaceRead (r : ℕ) (e : ℝ) : Form :=
  .add (if ind r = 2 then .lit (evenLog 2) else predict₂ (ind r) (e/2))
    (.scale (-1) (predict₂ ((ind r:ℝ)+1) (e/2)))

lemma replace_error (r : ℕ) (e : ℝ) (he : 0 < e) :
    |(replaceRead r e).run sample₂ - sample r| ≤ e := by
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
  have h₁ : |(if n = 2 then Form.lit (evenLog 2) else predict₂ n (e/2)).run sample₂ - lnZ n| ≤ e/2 := by
    split
    · rename_i hx
      rw [hx,Form.run, evenLog_correct 2 (by decide) (by decide),sub_self,abs_zero]
      positivity
    · exact predict_error₂ n _ (by exact_mod_cast (show 3 ≤ n by omega)) (by positivity)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := predict_error₂ (n+1) (e/2) (by linarith) (by positivity)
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
    |(translate e f).run sample₂ - f.run sample| ≤ e := by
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

def readout₂ (k M j : ℕ) := translate (1/16) (readout k M j)
def values₂ (p : ℕ → ℝ) (k M j : ℕ) := (readout₂ k M j).run p
def Ready₂ (k M : ℕ) (cut : ℕ → ℕ) (v : ℕ → ℝ) :=
  ∀ j, j ≤ M^2 → 0 < cut j ∧ 128*(readout₂ k M j).cost ≤ (cut j:ℝ) ∧
    |v j - values₂ (finiteSample₂ (cut j)) k M j| ≤ 1/32

lemma ready₂_accurate {k M : ℕ} {c : ℕ → ℕ} {v : ℕ → ℝ}
    (h : Ready₂ k M c v) : Accurate k M v := by
  intro j hj
  obtain ⟨hc,hl,hr⟩ := h j hj
  have hp : (0:ℝ) < c j := by exact_mod_cast hc
  have hq : |values₂ (finiteSample₂ (c j)) k M j - values₂ sample₂ k M j| ≤ 1/32 := by
    refine ((readout₂ k M j).stable _ _ _ (by positivity) (prime_error₂ (c j) hc)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  have ht : |values₂ sample₂ k M j - scan sample k M j| ≤ 1/16 :=
    translate_error (readout k M j) _ (by norm_num)
  rw [abs_le] at *
  constructor <;> linarith

def cut₂ (k M j : ℕ) : ℕ := ⌈128*(readout₂ k M j).cost⌉₊ + 1
def finiteValues₂ (k M j : ℕ) := values₂ (finiteSample₂ (cut₂ k M j)) k M j

lemma default₂ (k M : ℕ) : Ready₂ k M (cut₂ k M) (finiteValues₂ k M) := by
  intro j _
  refine ⟨Nat.succ_pos _,?_,by unfold finiteValues₂; simp⟩
  rw [cut₂,Nat.cast_add,Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

def Reconstruction₂ : Prop :=
  (∀ N : ℕ, 0 < N → ∀ r, |finiteSample₂ N r - sample₂ r| ≤ 4/(N:ℝ)) ∧
  familyInput₂ family₂ = sample₂ ∧
  (∀ k M j, |values₂ sample₂ k M j - scan sample k M j| ≤ 1/16) ∧
  ∀ k t, Ranked k t →
    (∀ M : ℕ, 1 ≤ M → ∀ c v, Ready₂ k M c v →
      (t+1 ≤ M → (passes k M v).Nonempty) ∧
      ((passes k M v).Nonempty → |decode k M v - t| ≤ 2 / (M:ℝ))) ∧
    ∀ w : ℕ → ℕ → ℝ, (∀ M, w M = values₂ sample₂ k M ∨ w M = finiteValues₂ k M) →
      Tendsto (fun M => decode k M (w M)) atTop (𝓝 t) ∧
      ∀ M : ℕ, 1 ≤ M →
        (t+1 ≤ M → (passes k M (w M)).Nonempty) ∧
        ((passes k M (w M)).Nonempty → |decode k M (w M) - t| ≤ 2 / (M:ℝ))

theorem second (rh : RiemannHypothesis) : Reconstruction₂ := by
  have ht (k M j : ℕ) : |values₂ sample₂ k M j - scan sample k M j| ≤ 1/16 :=
    translate_error (readout k M j) _ (by norm_num)
  refine ⟨prime_error₂,family_input₂,ht,?_⟩
  intro k t h
  constructor
  · intro M hm c v hv
    exact ⟨complete rh h hm (ready₂_accurate hv),certify rh h hm (ready₂_accurate hv)⟩
  intro w hw
  have good (M : ℕ) : Accurate k M (w M) := by
    rcases hw M with h|h <;> rw [h]
    · exact fun j _ => (ht k M j).trans (by norm_num)
    · exact ready₂_accurate (default₂ k M)
  refine ⟨?_,fun M hm => ⟨complete rh h hm (good M),certify rh h hm (good M)⟩⟩
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (t+1)), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (2/e))] with M hm hm' hb
  rw [Real.dist_eq]
  exact (certify rh h hm (good M) (complete rh h hm (good M) hm')).trans_lt
    ((div_lt_comm₀ (by exact_mod_cast hm) he).mpr hb)

theorem both (rh : RiemannHypothesis) : Reconstruction ∧ Reconstruction₂ :=
  ⟨finish rh, second rh⟩

end Zohre.Recover
end
#print Zohre.Recover.Reconstruction₂
#print axioms Zohre.Recover.both
