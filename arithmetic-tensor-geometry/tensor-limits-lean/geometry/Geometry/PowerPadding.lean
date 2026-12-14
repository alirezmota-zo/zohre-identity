import Geometry.BorderGrid
import Geometry.Exponent
import Geometry.Grid

/-!
# Selection by zero padding, Theorem 3.2

An embedded power gives a lower bound on the limiting lift rate. The
one-copy lift certificate extends by zero padding without any additional
terms. The two estimates suffice to tune the exponent.
-/

noncomputable section
namespace TensorLimits.Lifts
open Filter Topology
variable {α β : Type} {w : ℤ} {l m r : ℕ}

def mapAxis (f : α → β) : (m : ℕ) → Axis α m → Axis β m
  | 0, _ => ()
  | m+1, x => (f x.1,mapAxis f m x.2)

theorem power_subarray {S : Cube α} {T : Cube β} (f : α → β)
    (h : ∀ x y z, T (f x) (f y) (f z) = S x y z)
    (m : ℕ) (i j k : Axis α m) :
    power T m (mapAxis f m i) (mapAxis f m j) (mapAxis f m k) = power S m i j k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change α × Axis α m at i j k
    simp only [power,kron,mapAxis,h,ih]

theorem embedded_rate [Fintype α] [Fintype β] {S : Cube α} {P : Cube β}
    (f : Axis α l → β) (h : ∀ x y z, P (f x) (f y) (f z) = power S l x y z)
    (hl : 0 < l) (w : ℤ) :
    rate S w ^ l ≤ rate P w := by
  by_contra! ht
  obtain ⟨m,r,hm,hc,hr⟩ :=
    (rate_lt_iff ((rate_nonneg P w).trans_lt ht)).mp ht
  let g := mapAxis f m ∘ group α l m
  have hcan : Can S w (l*m) r := by
    have hp : HasLift (power P m) w r := hc
    apply hp.restrict (dvd_refl _) g g g
    intro x y z
    rw [power_mul]
    exact power_subarray f h m _ _ _
  rw [← pow_mul] at hr
  exact hr.not_ge ((rate_pow_le_rank S w (Nat.mul_pos hl hm)).trans (by exact_mod_cast hcan.bound))

open Classical in
def extendByZero [Nonempty α] (e : α ↪ β) (T : Cube α) : Cube β := fun x y z =>
  if x ∈ Set.range e ∧ y ∈ Set.range e ∧ z ∈ Set.range e then
    T (Function.invFun e x) (Function.invFun e y) (Function.invFun e z)
  else 0

theorem recover [Nonempty α] (e : α ↪ β) (T : Cube α) (x y z : α) :
    extendByZero e T (e x) (e y) (e z) = T x y z := by
  simp [extendByZero,Function.leftInverse_invFun e.injective _]

theorem extend_lift [Nonempty α] {T : Cube α} (h : HasLift T w r) (e : α ↪ β) :
    HasLift (extendByZero e T) w r := by
  classical
  obtain ⟨A,ha,ι,fi,hcard,a,b,c,he⟩ := h
  let ext (u : ι → α → ℚ) (i : ι) (x : β) :=
    if x ∈ Set.range e then u i (Function.invFun e x) else 0
  refine ⟨extendByZero e A,?_,ι,fi,hcard,ext a,ext b,ext c,?_⟩
  · intro x y z
    unfold extendByZero
    split
    · exact ha _ _ _
    · simp
  · intro x y z
    by_cases hx : x ∈ Set.range e
    · by_cases hy : y ∈ Set.range e
      · by_cases hz : z ∈ Set.range e
        · simp only [ext, if_pos hx, if_pos hy, if_pos hz]
          simp [extendByZero,hx,hy,hz,he]
        · simp only [ext, if_neg hz, mul_zero]
          simp [extendByZero,hz]
      · simp only [ext, if_neg hy, mul_zero, zero_mul]
        simp [extendByZero,hy]
    · simp only [ext, if_neg hx, zero_mul]
      simp [extendByZero,hx]

theorem axis_card [Fintype α] (m : ℕ) :
    ∃ _ : Fintype (Axis α m), Fintype.card (Axis α m) = Fintype.card α ^ m := by
  induction m with
  | zero => exact ⟨inferInstanceAs (Fintype Unit),by simp [Axis]⟩
  | succ m ih =>
    obtain ⟨fi,hfi⟩ := ih
    refine ⟨inferInstanceAs (Fintype (α × Axis α m)),?_⟩
    change Fintype.card (α × Axis α m) = _
    rw [Fintype.card_prod,hfi,pow_succ']


/-- Floor-free selection of a padded side. A constant factor loss in
rounding is absorbed by the strict gap in the exponent. -/
theorem select_side [Fintype α] (T : Cube α) (w : ℤ)
    {D a g : ℝ} (hD : (Fintype.card α:ℝ) ≤ D) (hd : 1 ≤ D)
    (hg : 0 < g) (ha : g < a) (h₁ : D^g < rate T w) (h₂ : rate T w < D^a) :
    ∃ l m : ℕ, 0 < l ∧ (Fintype.card α)^l ≤ m ∧
      (m:ℝ)^g < (rate T w)^l ∧ (liftRank T w l:ℝ) < (m:ℝ)^a := by
  have hp : 0 < D := zero_lt_one.trans_le hd
  obtain ⟨N,hN⟩ := ((rate_lt_iff (by positivity)).mp h₂).eventual (by positivity)
  have hr : 1 < rate T w / D^g := (one_lt_div (by positivity)).mpr h₁
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((2:ℝ)^g) hr
  let l := N+k+1
  have hl : 0 < l := by unfold l; omega
  have he := hk.trans_le (pow_le_pow_right₀ hr.le (show k ≤ l by unfold l; omega))
  rw [div_pow,lt_div_iff₀ (by positivity)] at he
  let m := ⌈D^l⌉₊
  have hm : D^l ≤ (m:ℝ) := Nat.le_ceil _
  have hu : (m:ℝ) ≤ 2*D^l := by
    have hlt : (m:ℝ) < D^l + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ hd (n:=l)]
  refine ⟨l,m,hl,?_,?_,?_⟩
  · exact_mod_cast (pow_le_pow_left₀ (by positivity) hD l).trans hm
  · apply lt_of_le_of_lt (Real.rpow_le_rpow (by positivity) hu hg.le)
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul hp.le,mul_comm (l:ℝ),Real.rpow_mul_natCast hp.le]
    exact he
  · have HH := pow_lt_pow_left₀ (hN l (by unfold l; omega))
      (Real.rpow_nonneg (by positivity) _) hl.ne'
    rw [root,Real.rpow_inv_natCast_pow (by positivity) hl.ne',
      ← Real.rpow_mul_natCast hp.le, mul_comm a,Real.rpow_natCast_mul hp.le] at HH
    exact HH.trans_le (Real.rpow_le_rpow (by positivity) hm (hg.trans ha).le)

theorem between_sides {d R a g : ℝ} (hd : 1 < d) (hg : 0 < g) (ha : g < a)
    (hr : 0 ≤ R) (hl : g < Real.log R / Real.log d) :
    ∃ D : ℝ, d < D ∧ D^g < R ∧ R < D^a := by
  have hd' := zero_lt_one.trans hd
  have hr' : 0 < R := lt_of_le_of_ne hr (by
    intro h
    rw [← h, Real.log_zero,zero_div] at hl
    exact hg.not_ge hl.le)
  have hs : d^g < R := by
    rw [← Real.log_lt_log_iff (by positivity) hr',Real.log_rpow hd']
    exact (lt_div_iff₀ (Real.log_pos hd)).mp hl
  have ht : d < R^g⁻¹ := by
    rw [← Real.rpow_lt_rpow_iff hd'.le (by positivity) hg,Real.rpow_inv_rpow hr hg.ne']
    exact hs
  have ho : 1 < R := lt_trans (Real.one_lt_rpow hd hg) hs
  have hi : R^a⁻¹ < R^g⁻¹ :=
    Real.rpow_lt_rpow_of_exponent_lt ho (by simpa only [one_div] using one_div_lt_one_div_of_lt hg ha)
  obtain ⟨D,hD,hU⟩ := exists_between (max_lt ht hi)
  have hdD := (le_max_left _ _).trans_lt hD
  have hD' := hd'.trans hdD
  refine ⟨D, hdD, ?_, ?_⟩
  · simpa only [Real.rpow_inv_rpow hr hg.ne'] using Real.rpow_lt_rpow hD'.le hU hg
  · have hp := hg.trans ha
    simpa only [Real.rpow_inv_rpow hr hp.ne'] using
      Real.rpow_lt_rpow (by positivity) ((le_max_right _ _).trans_lt hD) hp

def IsBinary (T : Cube α) := ∀ i j k, T i j k = 0 ∨ T i j k = 1

lemma binary_power {T : Cube α} (h : IsBinary T) (l : ℕ) : IsBinary (power T l) := by
  induction l with
  | zero => exact fun _ _ _ => Or.inr rfl
  | succ l ih =>
    intro x y z
    change α × Axis α l at x y z
    rcases h x.1 y.1 z.1 with h₁|h₁ <;>
      rcases ih x.2 y.2 z.2 with h₂|h₂ <;> simp [power,kron,h₁,h₂]

lemma binary_extend [Nonempty α] {T : Cube α} (h : IsBinary T) (e : α ↪ β) :
    IsBinary (extendByZero e T) := by
  intro x y z
  unfold extendByZero
  split
  · exact h _ _ _
  · exact Or.inl rfl

open TensorLimits.Extremal TensorLimits.Persistence

/-- The finite witness required by the converse of Theorem 3.2. A binary
cube with a strict one-copy certificate below a has asymptotic lift rate
strictly above the requested lower exponent g. -/
theorem padded_witness {g a : ℝ} (hg : 0 < g) (ha : g < a) (he : a ≤ alpha) :
    ∃ (m : ℕ) (P : Cube (Fin m)), 2 ≤ m ∧ IsBinary P ∧
    (m:ℝ)^g < rate P 2 ∧ ∃ r, HasLift P 2 r ∧ (r:ℝ) < (m:ℝ)^a := by
  obtain ⟨_,⟨B,hB,rfl⟩,hgt⟩ := exists_lt_of_lt_csSup
    (show exponents.Nonempty from ⟨_,unitBase,unit_eligible,rfl⟩) (ha.trans_le he)
  have hd := d_gt_one B
  obtain ⟨D,hD,h₁,h₂⟩ := between_sides hd hg ha (rate_nonneg (asInt B) 2) hgt
  obtain ⟨l,m,hl,hm,hr,hc⟩ := select_side (asInt B) 2 (by simpa using hD.le)
    (hd.trans hD).le hg ha h₁ h₂
  rw [Fintype.card_fin] at hm
  obtain ⟨fi,hfi⟩ := axis_card (α:=Fin B.d) l
  rw [Fintype.card_fin] at hfi
  have hd₂ : 2 ≤ B.d^l := B.two.trans (Nat.le_self_pow hl.ne' B.d)
  letI : Nonempty (Axis (Fin B.d) l) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Axis (Fin B.d) l) ≤ Fintype.card (Fin m) by rw [hfi,Fintype.card_fin]; exact hm)
  have hb : IsBinary (asInt B) := by
    intro x y z
    unfold asInt
    split <;> simp
  refine ⟨m, extendByZero e (power (asInt B) l), hd₂.trans hm,
    binary_extend (binary_power hb _) e,?_,_,extend_lift (rank_can (asInt B) 2 l) e,hc⟩
  exact hr.trans_le (embedded_rate e (recover e _) hl 2)


/-- A fixed certificate can be chosen to be difficult at all lengths
even when complex border decompositions and arbitrary even moduli are
allowed. There is no requirement of bounded local coefficients. -/
theorem padded_border_witness {g a : ℝ} (hg : 0 < g) (ha : g < a) (he : a ≤ alpha) :
    ∃ (m : ℕ) (P : Cube (Fin m)), 2 ≤ m ∧ IsBinary P ∧
    (∃ r, HasLift P 2 r ∧ (r:ℝ) < (m:ℝ)^a) ∧
      ∀ t : ℕ, 0 < t → ∀ (w : ℤ) (r : ℕ), 2 ∣ w →
        BorderLift (power P t) w r → ((m:ℝ)^g)^t < (r:ℝ) := by
  obtain ⟨m,P,hm,hb,hR,hc⟩ := padded_witness hg ha he
  refine ⟨m,P,hm,hb,hc,?_⟩
  intro t ht w r hw h
  obtain ⟨A,hA,hB⟩ := h
  have hr : CanBorder P 2 t r := ⟨A,fun x y z => hw.trans (hA x y z),hB⟩
  exact (pow_lt_pow_left₀ hR (by positivity) ht.ne').trans_le
    ((rate_pow_le_borderRank P 2 ht).trans (by exact_mod_cast hr.bound))

end TensorLimits.Lifts
