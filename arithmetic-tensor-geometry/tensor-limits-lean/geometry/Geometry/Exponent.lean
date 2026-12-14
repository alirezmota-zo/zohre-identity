import Geometry.Descent

/-!
# The extremal exponent of integral lifts (Proposition 3.1)

The two geometric inputs are stated separately. The lower estimate uses
the finite test itself. There is no appeal to a uniform convergence rate
across all Boolean cubes. The upper input is the fixed-tensor asymptotic
rank estimate, expressed as the modulus-zero rate (exact equality).
-/

noncomputable section
namespace TensorLimits.Extremal
open TensorLimits.Blocks TensorLimits.Persistence
open Finset
variable {B : Base} {u v n m j r M : ℕ}

def asInt (B : Base) : Lifts.Cube (Fin B.d) :=
  fun i j k => if B.S i j k = 1 then 1 else 0

theorem asInt_cast (hb : Eligible B) (i j k : Fin B.d) :
    (asInt B i j k : ℚ) = B.S i j k := by
  rcases hb.1 i j k with h|h <;> simp [asInt,h]

def digits (B : Base) : (m : ℕ) → Fin (B.d^m) → Lifts.Axis (Fin B.d) m
  | 0, _ => ()
  | m+1, x => (B.lo (m:=m) x, digits B m (B.hi (m:=m) x))

theorem digits_power (hb : Eligible B) (m : ℕ) (i j k : Fin (B.d^m)) :
    (Lifts.power (asInt B) m (digits B m i) (digits B m j) (digits B m k) : ℚ) =
      B.power m i j k := by
  induction m with
  | zero => simp [Base.power,Lifts.power]
  | succ m ih =>
    simp only [Lifts.power,Lifts.kron,digits,Int.cast_mul,ih,asInt_cast hb,Base.power]
    exact mul_comm _ _

theorem cp_sum {ι : Type} (s : Finset ι) (a b c : ι → Fin n → ℚ) :
    HasCP (fun x y z => ∑ t ∈ s, a t x * b t y * c t z) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasCP.nil (n:=n))
  | @insert t s ht ih =>
    simpa only [sum_insert ht, card_insert_of_notMem ht] using HasCP.cons (a t) (b t) (c t) ih

theorem cp_pad {T : Cube n} (h : HasCP T r) (hr : r ≤ M) : HasCP T M := by
  induction M, hr using Nat.le_induction with
  | base => exact h
  | succ M _ ih => simpa using HasCP.cons (fun _ => 0) (fun _ => 0) (fun _ => 0) ih

theorem sq_zero (xs : List (Pos n)) : sqSum (fun _ _ _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨a,b,c⟩; simp [sqSum,ih]

theorem exact_supply (hb : Eligible B) (h : Lifts.Can (asInt B) 2 m r)
    (hm : 0 < M) (hr : r ≤ M) (t : ℕ) :
    Reading .ordinary (B.power m) 2 t 0 M := by
  obtain ⟨A,ha,ι,fi,hi,a,b,c,he⟩ := h
  let f := digits B m
  let Z : Cube (B.d ^ m) := fun x y z => (A (f x) (f y) (f z) : ℚ)
  refine ⟨Z,fun _ _ _ => 0,⟨hm,?_,?_,?_⟩,?_⟩
  · apply cp_pad (r:=r) _ hr
    unfold Z
    simp only [he]
    rw [← hi]
    exact cp_sum univ (fun i x => a i (f x)) (fun i y => b i (f y)) (fun i z => c i (f z))
  · intro x y z
    exact ⟨A (f x) (f y) (f z),by simp [Z]⟩
  · intro x y z
    obtain ⟨g,hg⟩ := ha (f x) (f y) (f z)
    refine ⟨g,?_⟩
    rw [← digits_power hb]
    have heq : Lifts.power (asInt B) m (f x) (f y) (f z) = A (f x) (f y) (f z) + 2*g := by omega
    change (Lifts.power (asInt B) m (f x) (f y) (f z) : ℚ) = _
    rw [heq]
    simp [Z]
  · intro xs _ _
    simp [sq_zero]

def Cheap (B : Base) (u v : ℕ) :=
  ∃ j r : ℕ, 0 < j ∧ Lifts.Can (asInt B) 2 j r ∧ r^v < (B.d^j)^u

theorem cheap_of_rate (hv : 0 < v)
    (h : Lifts.rate (asInt B) 2 < (B.d : ℝ)^((u:ℝ)/v)) : Cheap B u v := by
  have hd : 0 < B.d := by have := B.two; omega
  have hd' : 0 < (B.d:ℝ) := by exact_mod_cast hd
  obtain ⟨j,r,hj,hcan,hr⟩ := (Lifts.rate_lt_iff (by positivity)).mp h
  refine ⟨j,r,hj,hcan,?_⟩
  have hh := pow_lt_pow_left₀ hr (by positivity) hv.ne'
  rw [← pow_mul, Nat.mul_comm j v,pow_mul,← Real.rpow_mul_natCast hd'.le,
    div_mul_cancel₀ _ (by positivity),Real.rpow_natCast,← pow_mul,Nat.mul_comm u j,pow_mul] at hh
  exact_mod_cast hh

theorem enough_copies (h : Cheap B u v) :
    ∃ D n₀, ∀ n ≥ n₀, ∃ m r,
      B.d^m ≤ 2^n ∧ 2^n ≤ 2^D * B.d^m ∧ Lifts.Can (asInt B) 2 m r ∧ r^v < 2^(u*n) := by
  obtain ⟨j,r,hj,hc,hr⟩ := h
  let d := B.d^j
  have hd : 1 < d := lt_of_lt_of_le B.two (Nat.le_self_pow hj.ne' B.d)
  refine ⟨d,d,?_⟩
  intro n hn
  have hdn : d ≤ 2^n := hn.trans (Nat.lt_two_pow_self.le)
  let k := Nat.log d (2^n)
  have hk : 0 < k := Nat.log_pos hd hdn
  have hlow : d^k ≤ 2^n := Nat.pow_log_le_self d (by positivity)
  have hhi : 2^n < d^(k+1) := Nat.lt_pow_succ_log_self hd _
  refine ⟨k*j,r^k,?_,?_,hc.repeat k,?_⟩
  · rw [Nat.mul_comm,pow_mul]; exact hlow
  · rw [Nat.mul_comm k j,pow_mul]
    rw [pow_succ'] at hhi
    exact hhi.le.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  · have hlt := Nat.pow_lt_pow_left hr hk.ne'
    rw [Nat.pow_right_comm r,Nat.pow_right_comm d] at hlt
    rw [Nat.mul_comm,pow_mul]
    exact hlt.trans_le (Nat.pow_le_pow_left hlow _)

theorem common_threshold {A : ℕ} (ha : 1 < A) (hv : 0 < v) :
    ∃ M : ℕ, 0 < M ∧ M^v < A ∧ ∀ r : ℕ, r^v < A → r ≤ M := by
  let P := fun m : ℕ => m^v < A
  have h : P 1 := by simpa [P]
  have aux : ∀ r : ℕ, r^v < A → r ≤ Nat.findGreatest P A := by
    intro r hr
    exact Nat.le_of_not_gt fun hn => Nat.findGreatest_is_greatest hn
      ((Nat.le_self_pow hv.ne' r).trans hr.le) hr
  exact ⟨_,aux 1 h,Nat.findGreatest_spec ha.le h,aux⟩

theorem finite_supply (L : List Base) (ok : ∀ B ∈ L, Eligible B)
    (cheap : ∀ B ∈ L, Cheap B u v) :
    ∃ D n₀, ∀ n ≥ n₀, ∀ M, 0 < M → (∀ r : ℕ, r^v < 2^(u*n) → r ≤ M) →
      Supply .ordinary L D n 2 n 0 M := by
  induction L with
  | nil => exact ⟨0,0,by simp [Supply]⟩
  | cons B L ih =>
    obtain ⟨D₁,n₁,h₁⟩ := enough_copies (cheap B (by simp))
    obtain ⟨D₂,n₂,h₂⟩ := ih (fun b hb => ok b (by simp [hb]))
      (fun b hb => cheap b (by simp [hb]))
    refine ⟨D₁+D₂,n₁+n₂,?_⟩
    intro n hn M hm hM S hs
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨m,r,hl,hu,hc,hr⟩ := h₁ n (by omega)
      exact ⟨m,hl,hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega))), exact_supply (ok S (by simp)) hc hm (hM r hr) n⟩
    · obtain ⟨m,hl,hu,hc⟩ := h₂ n (by omega) M hm hM S hs
      exact ⟨m,hl,hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega))),hc⟩

/-- Every positive rational exponent strictly below 2/√3 is reached by
some eligible base, conditional only on the finite geometric test. -/
theorem rate_witness (test : FiniteTest .ordinary) (hu : 0 < u) (h : Below u v) :
    ∃ B, Eligible B ∧ (B.d:ℝ)^((u:ℝ)/v) ≤ Lifts.rate (asInt B) 2 := by
  by_contra! hn
  obtain ⟨L,ok,htest⟩ := test u v 1 h (by decide)
  obtain ⟨D,n₁,h₁⟩ := finite_supply (u:=u) (v:=v) L ok
    (fun B hb => cheap_of_rate h.1 (hn B (ok B hb)))
  obtain ⟨n₂,h₂⟩ := htest D
  let n := n₁+n₂+1
  have hp : 0 < n := by unfold n; omega
  have ha : 1 < 2^(u*n) := one_lt_pow₀ (by decide) (Nat.mul_pos hu hp).ne'
  obtain ⟨M,hm,hl,hM⟩ := common_threshold ha h.1
  have hh := h₂ n (by unfold n; omega) 2 n 0 M (by decide) (by decide) hp
    (by simp) (h₁ n (by unfold n; omega) M hm hM)
  simp only [Budget,mul_zero,add_zero,mul_pow] at hh
  exact (Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos hp)).not_ge hh


def exponent (B : Base) : ℝ :=
  Real.log (Lifts.rate (asInt B) 2) / Real.log B.d

def exponents : Set ℝ := {x | ∃ B, Eligible B ∧ exponent B = x}
def alpha : ℝ := sSup exponents
def gamma : ℝ := 2 / Real.sqrt 3
def beta : ℝ := 10161/8503

lemma d_gt_one (B : Base) : 1 < (B.d : ℝ) := by
  exact_mod_cast (show 1 < B.d from B.two)

theorem exponent_le {x : ℝ} (hx : 0 ≤ x) (h : Lifts.rate (asInt B) 2 ≤ (B.d:ℝ)^x) :
    exponent B ≤ x := by
  have hd := d_gt_one B
  have hd' : 0 < (B.d : ℝ) := zero_lt_one.trans hd
  rcases (Lifts.rate_nonneg (asInt B) 2).eq_or_lt with he|hp
  · simpa [exponent,← he] using hx
  apply (div_le_iff₀ (Real.log_pos hd)).mpr
  rw [← Real.log_rpow hd']
  exact Real.log_le_log hp h

theorem le_exponent {x : ℝ} (h : (B.d:ℝ)^x ≤ Lifts.rate (asInt B) 2) :
    x ≤ exponent B := by
  have hd := d_gt_one B
  have hd' : 0 < (B.d : ℝ) := zero_lt_one.trans hd
  apply (le_div_iff₀ (Real.log_pos hd)).mpr
  rw [← Real.log_rpow hd']
  exact Real.log_le_log (by positivity) h

theorem exponent_bounded : BddAbove exponents := by
  refine ⟨2,?_⟩
  rintro _ ⟨B,_,rfl⟩
  have hc : Lifts.Can (asInt B) 2 1 (B.d ^ 2) := by
    let f : Lifts.Axis (Fin B.d) 1 → Fin B.d := fun x => x.1
    have hp := (Lifts.cp_slice (asInt B)).pullback f
    rw [Fintype.card_fin] at hp
    refine ⟨_,?_,hp⟩
    intro i j k
    simp [Lifts.power,Lifts.kron,Lifts.pull,f]
  refine exponent_le (by norm_num) (le_trans (Lifts.rate_le_root _ _ (show 0 < 1 by decide)) ?_)
  simpa [Lifts.root] using (show (Lifts.liftRank (asInt B) 2 1:ℝ) ≤ (B.d:ℝ)^2 by
    exact_mod_cast hc.bound)

theorem rate_mod_le_zero (B : Base) (w : ℤ) :
    Lifts.rate (asInt B) w ≤ Lifts.rate (asInt B) 0 := by
  by_contra! hn
  have hp := (Lifts.rate_nonneg _ _).trans_lt hn
  obtain ⟨m,s,hm,⟨A,hA,hcp⟩,hs⟩ := (Lifts.rate_lt_iff hp).mp hn
  have hw : Lifts.Cong w (Lifts.power (asInt B) m) A := by
    intro i j k
    exact dvd_trans (dvd_zero w) (hA i j k)
  exact (lt_irrefl _) ((Lifts.rate_lt_iff hp).mpr ⟨m,s,hm,⟨A,hw,hcp⟩,hs⟩)

/-- The external fixed-base asymptotic rank input (2.1), used here
only for Boolean tensors. The modulus zero requires literal equality. -/
def UniversalUpper : Prop :=
  ∀ B, Eligible B → Lifts.rate (asInt B) 0 ≤ (B.d:ℝ)^beta

theorem alpha_le_beta (h : UniversalUpper) : alpha ≤ beta := by
  refine csSup_le (show exponents.Nonempty from ⟨_,unitBase,unit_eligible,rfl⟩) ?_
  rintro _ ⟨B,hb,rfl⟩
  exact exponent_le (by unfold beta; positivity) ((rate_mod_le_zero B 2).trans (h B hb))

lemma below_of_real (hu : 0 < u) (hv : 0 < v) (h : (u:ℝ)/v < gamma) : Below u v := by
  have hx : 0 < (u:ℝ)/v * Real.sqrt 3 := by positivity
  have hh := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)).mp h
  have hs := pow_lt_pow_left₀ hh hx.le (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num),div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)] at hs
  rw [mul_comm _ (3:ℝ),sq (u:ℝ),sq (v:ℝ),show (2:ℝ)^2 = 4 by norm_num] at hs
  exact ⟨hv,by exact_mod_cast hs⟩

theorem gamma_le_alpha (test : FiniteTest .ordinary) : gamma ≤ alpha := by
  by_contra! h
  have hg : 0 < gamma := by unfold gamma; positivity
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt h hg)
  have hp : 0 < (q:ℝ) := (le_max_right _ _).trans_lt hq
  have hn : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hp)
  have hr : (q:ℝ) = (q.num.toNat:ℝ) / q.den := by
    rw [Rat.cast_def,← Int.cast_natCast q.num.toNat,Int.toNat_of_nonneg hn.le]
  rw [hr] at hq hq'
  have hu : 0 < q.num.toNat := by omega
  obtain ⟨B,hb,hB⟩ := rate_witness test hu (below_of_real hu q.den_pos hq')
  have ha : exponent B ≤ alpha := le_csSup exponent_bounded ⟨B,hb,rfl⟩
  exact ((le_max_left _ _).trans_lt hq).not_ge ((le_exponent hB).trans ha)

theorem extremal_bounds (test : FiniteTest .ordinary) (upper : UniversalUpper) :
    2 / Real.sqrt 3 ≤ alpha ∧ alpha ≤ 10161 / 8503 :=
  ⟨gamma_le_alpha test, alpha_le_beta upper⟩

end TensorLimits.Extremal
