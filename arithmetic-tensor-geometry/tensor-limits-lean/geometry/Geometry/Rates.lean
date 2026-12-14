import Geometry.Lifts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Rates of rational decompositions of integral lifts. Strict exponential
thresholds permit a proof without interchanging any limits. -/
namespace TensorLimits.Lifts
noncomputable section
variable {α β : Type} {S A : Cube α} {w : ℤ} {r c q : ℕ}

def pull (A : Cube α) (f : β → α) : Cube β := fun x y z => A (f x) (f y) (f z)

lemma CP.pullback (h : CP A r) (f : β → α) : CP (pull A f) r := by
  obtain ⟨ι,ft,hc,a,b,c,hp⟩ := h
  exact ⟨ι,ft,hc,fun i => a i ∘ f, fun i => b i ∘ f, fun i => c i ∘ f,
    fun x y z => hp _ _ _⟩

def split (α : Type) (n : ℕ) :
    (m : ℕ) → Axis α (n+m) → Axis α m × Axis α n
  | 0, x => ((),x)
  | m+1, x => let y := split α n m x.2; ((x.1,y.1), y.2)

lemma power_add (S : Cube α) (n m : ℕ) :
    power S (n+m) = pull (kron (power S m) (power S n)) (split α n m) := by
  induction m with
  | zero =>
    funext x y z
    simp [power, pull, kron, split]
  | succ m ih =>
    change kron S (power S (n+m)) = _
    rw [ih]
    funext x y z
    simp [pull, kron, split, power, mul_assoc]

def group (α : Type) (j : ℕ) :
    (v : ℕ) → Axis α (j*v) → Axis (Axis α j) v
  | 0, _ => ()
  | v+1, x => let y := split α (j*v) j x; (y.1, group α j v y.2)

lemma power_mul (S : Cube α) (j v : ℕ) :
    power S (j*v) = pull (power (power S j) v) (group α j v) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change power S (j*v+j) = _
    rw [power_add, ih]
    funext x y z
    rfl

theorem cost_le {y G : ℝ} (hy : 0 < y) (hG : 1 ≤ G)
    (hs : (r : ℝ) * G + c ≤ y * G) (v q : ℕ) :
    (cost r c v q : ℝ) ≤ y^v * G^q := by
  have hG' : 0 < G := by linarith
  induction v generalizing q with
  | zero =>
    cases q with
    | zero => simp [cost]
    | succ q => simpa [cost] using (one_le_pow₀ hG : 1 ≤ G^(q+1))
  | succ v ih =>
    cases q with
    | zero => simp only [cost,Nat.cast_zero]; positivity
    | succ q =>
      rw [cost, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      calc
        _ ≤ (r:ℝ) * (y^v * G^(q+1)) + c * (y^v * G^q) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih _) (by positivity))
            (mul_le_mul_of_nonneg_left (ih _) (by positivity))
        _ = ((r:ℝ)*G + c) * (y^v*G^q) := by ring
        _ ≤ (y*G) * (y^v*G^q) := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by ring

theorem cost_rate {x : ℝ} (hx : (r : ℝ) < x) (c q : ℕ) :
    ∃ v : ℕ, 0 < v ∧ (cost r c v q : ℝ) < x^v := by
  obtain ⟨y,hy,hx'⟩ := exists_between hx
  have hpos : 0 < y := lt_of_le_of_lt (by positivity) hy
  let G := (c:ℝ)/(y-r)+1
  have hd : 0 < y - r := sub_pos.mpr hy
  have hG : 1 ≤ G := le_add_of_nonneg_left (by positivity)
  have hs : (r:ℝ)*G + c ≤ y*G := by
    have h : (y-r)*G = (c:ℝ)+(y-r) := by
      dsimp [G]
      rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one]
    linarith
  obtain ⟨v,hv⟩ := pow_unbounded_of_one_lt (G^q) ((one_lt_div hpos).mpr hx')
  have hv' : 0 < v := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    rw [this,pow_zero] at hv
    exact (one_le_pow₀ hG).not_gt hv
  rw [div_pow, lt_div_iff₀ (pow_pos hpos _), mul_comm] at hv
  exact ⟨v,hv',lt_of_le_of_lt (cost_le hpos hG hs v q) hv⟩

def Can (S : Cube α) (w : ℤ) (j r : ℕ) := ∃ A, Cong w (power S j) A ∧ CP A r

def Below (S : Cube α) (w : ℤ) (x : ℝ) :=
  ∃ j r : ℕ, 0 < j ∧ Can S w j r ∧ (r:ℝ) < x^j

lemma axis_fintype [Fintype α] (m : ℕ) : Nonempty (Fintype (Axis α m)) := by
  induction m with
  | zero => exact ⟨inferInstanceAs (Fintype Unit)⟩
  | succ m ih =>
    letI := Classical.choice ih
    exact ⟨inferInstanceAs (Fintype (α × Axis α m))⟩

/-- Every strict rational-product exponential threshold agrees for w and w^q. -/
theorem below_pow [Fintype α] (hq : 0 < q) (x : ℝ) :
    Below S (w^q) x ↔ Below S w x := by
  constructor
  · rintro ⟨j,r,hj,⟨A,ha,hr⟩,hx⟩
    have hd : w ∣ w^q := dvd_pow_self _ hq.ne'
    exact ⟨j,r,hj,⟨A,fun a b c => hd.trans (ha a b c),hr⟩,hx⟩
  · rintro ⟨j,r,hj,⟨A,ha,hr⟩,hx⟩
    letI := Classical.choice (axis_fintype (α := α) j)
    let c := Fintype.card (Axis α j)^2
    obtain ⟨v,hv,ht⟩ := cost_rate hx c q
    refine ⟨j*v, cost r c v q, Nat.mul_pos hj hv, ?_, by rwa [pow_mul]⟩
    refine ⟨pull (trunc (power S j) A v q) (group α j v), ?_,
      (trunc_cp hr (cp_slice _) v q).pullback _⟩
    rw [power_mul]
    exact fun x y z => trunc_mod ha v q _ _ _

end
end TensorLimits.Lifts
