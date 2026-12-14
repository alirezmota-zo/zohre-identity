import TensorLimits.Division
import TensorLimits.Seeds
import TensorLimits.Rounding

/-! Two explicit masked reading constructions. The precision construction
uses dyadic digit slots with a fixed final multiplier w, so it works for
non-dyadic moduli without rounding a whole row. -/
namespace TensorLimits.Precision
open TensorLimits.Depth TensorLimits.Seeds
open TensorLimits.Rounding (Reads)

def pack (w : Int) (h : Nat) (f : Nat → Bool) : Nat → Rat
  | 0 => 0
  | n+1 => (((bit (f n) * ((2^h : Int)/w) : Int) : Rat) + pack w h f n) / 2^h

variable {w : Int} {h : Nat} {K : Rat}

theorem slot (hw : 2 ≤ w) (_hh : 0 < h) (b : Bool) :
    let A := (2 : Rat)^h
    let t := ((bit b * ((2^h : Int)/w) : Int) : Rat)
    0 ≤ t ∧ t+1 ≤ A ∧
    -(w : Rat) ≤ w*t - (bit b : Rat)*A ∧ w*t - (bit b : Rat)*A ≤ 0 := by
  let D := (2 : Int)^h
  have hp : 0 < D := Int.pow_pos (by decide)
  have h₀ : 0 ≤ D/w := Int.ediv_nonneg (by omega) (by omega)
  have h₁ := Int.emod_nonneg D (by omega : w ≠ 0)
  have h₂ := Int.emod_lt_of_pos D (by omega : 0 < w)
  have h₃ := Int.mul_ediv_add_emod D w
  have h₄ := Int.mul_le_mul_of_nonneg_right hw h₀
  have hn : D/w+1 ≤ D := by
    by_cases hd : D/w = 0 <;> omega
  have he : (D : Rat) = 2^h := by simp [D,Rat.intCast_pow]
  dsimp only
  rw [← he]
  have ha : 0 ≤ bit b * (D/w) := by cases b <;> simp [bit] <;> omega
  have hb : bit b * (D/w) + 1 ≤ D := by cases b <;> simp [bit] <;> omega
  have hc : -w ≤ w*(bit b*(D/w))-bit b*D := by cases b <;> simp [bit] <;> omega
  have hd : w*(bit b*(D/w))-bit b*D ≤ 0 := by cases b <;> simp [bit] <;> omega
  have he₁ := Rat.intCast_le_intCast.mpr ha
  have he₂ := Rat.intCast_le_intCast.mpr hb
  have he₃ := Rat.intCast_le_intCast.mpr hc
  have he₄ := Rat.intCast_le_intCast.mpr hd
  simp only [Rat.intCast_zero,Rat.intCast_one,Rat.intCast_add,Rat.intCast_sub,
    Rat.intCast_neg,Rat.intCast_mul] at he₁ he₂ he₃ he₄ ⊢
  exact ⟨he₁,he₂,he₃,he₄⟩

theorem pack_unit (hw : 2 ≤ w) (hh : 0 < h) (f : Nat → Bool) (n : Nat) :
    0 ≤ pack w h f n ∧ pack w h f n ≤ 1 := by
  induction n with
  | zero => rw [pack];constructor <;> decide
  | succ n ih =>
    obtain ⟨ha,hb,_,_⟩ := slot hw hh (f n)
    have hp : 0 < (2 : Rat)^h := by
      rw [← Rat.zpow_natCast]
      exact Rat.zpow_pos (by decide)
    rw [pack]
    constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] <;> grind

theorem pack_grid (w : Int) (h : Nat) (f : Nat → Bool) (n : Nat) :
    Grid (h*n) (pack w h f n) := by
  induction n with
  | zero => exact ⟨0,by simp [pack,Rat.mul_zero]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨2^(h*n)*(bit (f n) * ((2^h : Int)/w))+z,?_⟩
    have hp : 0 < (2 : Rat)^h := by
      rw [← Rat.zpow_natCast]
      exact Rat.zpow_pos (by decide)
    rw [pack,Nat.mul_succ,Division.pow_sum,Rat.intCast_add,Rat.intCast_mul ((2:Int)^(h*n)),
      Rat.intCast_pow,Rat.intCast_ofNat,←hz,Rat.mul_assoc,Rat.mul_comm (2^h : Rat),
      Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.mul_add]


theorem decode (hw : 2 ≤ w) (hh : 0 < h) (hk : 0 < K) (hs : (w : Rat)*K ≤ 2^h)
    (f : Nat → Bool) (n j : Nat) (hj : j < n) :
    Rounding.Reads ((w : Rat)*(2^h : Rat)^j * pack w h f n) (f (n-1-j)) w K := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have hp : 0 < (2 : Rat)^h := by
      rw [← Rat.zpow_natCast]
      exact Rat.zpow_pos (by decide)
    have hw' : 0 ≤ (w : Rat) := by
      have := Rat.intCast_le_intCast.mpr (show 0 ≤ w by omega)
      simpa using this
    cases j with
    | zero =>
      refine ⟨0,?_⟩
      obtain ⟨ha,hb⟩ := pack_unit hw hh f n
      have h₀ := Rat.mul_le_mul_of_nonneg_left ha hw'
      have h₁ := Rat.mul_le_mul_of_nonneg_left hb hw'
      obtain ⟨_,_,hu,hv⟩ := slot hw hh (f n)
      have h₂ := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt (Rat.inv_pos.mpr hk))
      rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt hk),Rat.mul_one] at h₂
      simp only [Nat.add_sub_cancel,Nat.sub_zero,Rat.pow_zero,Rat.mul_one,
        Int.mul_zero,Int.add_zero,pack]
      change - (1/K) ≤ (w : Rat) * _ - (bit (f n) : Rat) ∧ _ - (bit (f n) : Rat) ≤ _
      constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
        rw [Rat.sub_eq_add_neg,Rat.add_mul, Rat.mul_assoc (w : Rat),
          Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.div_def] <;> grind
    | succ j =>
      obtain ⟨g,ha,hb⟩ := ih j (by omega)
      let u := (2^h : Int)^j * (bit (f n) * ((2^h : Int)/w))
      refine ⟨g+u,?_⟩
      rw [show n+1-1-(j+1) = n-1-j by omega,pack,Rat.pow_succ]
      have he : (w : Rat) * ((2^h : Rat)^j * 2^h) * ((((bit (f n) * ((2^h : Int)/w)) : Int) : Rat) + pack w h f n) / 2^h =
          (w : Rat)*(2^h : Rat)^j * pack w h f n + w * (u : Rat) := by
        unfold u
        rw [Rat.intCast_mul ((2^h:Int)^j),Rat.intCast_pow,Rat.intCast_pow,Rat.intCast_ofNat,
          ← Rat.mul_assoc,Rat.mul_assoc, Rat.mul_comm (2^h : Rat),
          ← Rat.mul_assoc,Rat.mul_div_cancel (Rat.ne_of_gt hp)]
        grind
      rw [Rat.div_def] at he ⊢
      simp only [Rat.intCast_add,Rat.intCast_mul] at ha hb ⊢
      grind



def readout (w : Int) (h R C : Nat) (a : Nat → Rat) (x : Nat) :=
  if x/C < R then (w : Rat)*(2^h : Rat)^(x%C) * a (x/C) else 0

theorem scaled_grid {q : Rat} {n m : Nat} (hg : Grid n q) (hn : n ≤ m) (a : Int) :
    Grid m ((a : Rat)*q) := by
  obtain ⟨t,ht⟩ := hg
  refine ⟨2^(m-n)*a*t,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,←ht]
  have he : (2 : Rat)^m = 2^(m-n)*2^n := by
    rw [← Division.pow_sum, Nat.sub_add_cancel hn]
  rw [he]
  grind

theorem precision_cells (hw : 2 ≤ w) (hh : 0 < h) (hk : 0 < K) (hs : (w : Rat)*K ≤ 2^h)
    (R C b r : Nat) (hc : h*C ≤ min b r) (f : Nat → Bool) :
    ∃ a : Nat → Rat, (∀ i j : Nat, Grid r ((w : Rat)*(2^h : Rat)^j * a i)) ∧
      (∀ x, Grid b (readout w h R C a x)) ∧
      (∀ x, x < R*C → Rounding.Reads (readout w h R C a x) (f x) w K) := by
  let labels := fun i j => f (i*C+(C-1-j))
  let a := fun i => pack w h (labels i) C
  have hg (m : Nat) (hm : h*C ≤ m) (i j : Nat) :
      Grid m ((w : Rat)*(2^h : Rat)^j * a i) := by
    have ht := scaled_grid (pack_grid w h (labels i) C) hm (w*(2^h : Int)^j)
    rw [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_pow,Rat.intCast_ofNat] at ht
    exact ht
  refine ⟨a,hg r (by omega),?_,?_⟩
  · intro x
    unfold readout
    split
    · exact hg b (by omega) _ _
    · exact ⟨0,by simp [Rat.mul_zero]⟩
  · intro x hx
    have hp : 0 < C := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
    have hr := (Nat.div_lt_iff_lt_mul hp).mpr hx
    have hj := Nat.mod_lt x hp
    rw [readout,if_pos hr]
    have he := decode hw hh hk hs (labels (x/C)) C (x%C) hj
    have heq : labels (x/C) (C-1-x%C) = f x := by
      unfold labels
      rw [show C-1-(C-1-x%C) = x%C by omega,Nat.mul_comm (x/C) C,Nat.div_add_mod]
    rw [heq] at he
    exact he

theorem seed_cells (hw : 2 ≤ w) (hk : 0 < K) (d r R C : Nat) (hc : 0 < C)
    (hr : d*(2^(C-1)-1) ≤ r) (f : Nat → Bool) :
    (∀ j, j < C → ∀ p : Tree j, d*p.den ≤ r) ∧
    ∃ a : Nat → Int, ∀ x, x < R*C →
      Rounding.Reads ((output w R C a x : Int):Rat) (f x) w K := by
  obtain ⟨a,_,ho,_,_⟩ := masked_table hw R C hc f
  refine ⟨fun j hj p => Nat.le_trans (depth_bound hj d p) hr,a,?_⟩
  intro x hx
  refine ⟨output w R C a x / w,?_⟩
  have he := Int.emod_add_mul_ediv (output w R C a x) w
  rw [ho x hx] at he
  unfold bit at he
  rw [he]
  have := Rat.inv_pos.mpr hk
  rw [Rat.div_def]
  grind


/-- The larger of two fixed masked arrays. The logarithm here is
floor(log₂(2+r/d)), with d the valuation of the modulus. -/
theorem combined_cells (D S b r d h : Nat) (hs : 4 ≤ S) (hh : 0 < h) :
    ∃ R C J : Nat, 0 < C ∧ R+C+1 ≤ S ∧ R+2 ≤ S ∧
      d*(2^(C-1)-1) ≤ r ∧ h*J ≤ min b r ∧
      min D (S*(min b r + min S (2+r/d).log2)) ≤
        (21+6*h)*min D (max (R*C) (R*J)) := by
  let R := S/2
  let C := min (S/4) (2+r/d).log2
  let J := min b r / h
  have hn : 2+r/d ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (by decide) _)
  have hl : 1 ≤ (2+r/d).log2 := (Nat.le_log2 hn).mpr (by simp)
  have hc : 0 < C := by unfold C; omega
  refine ⟨R,C,J,hc,by unfold R C; omega,by unfold R; omega,?_,Nat.mul_div_le _ _,?_⟩
  · have hp := (Nat.le_log2 hn).mp (show C ≤ (2+r/d).log2 by unfold C; omega)
    have hpow : 2^C = 2^(C-1)*2 := by rw [← Nat.pow_succ,show (C-1).succ = C by omega]
    apply Nat.le_trans _ (Nat.mul_div_le r d)
    apply Nat.mul_le_mul_left
    generalize r / d = T at hp ⊢
    omega
  · let M := max (R*C) (R*J)
    have hr : S ≤ 3*R := by unfold R; omega
    have h₀ : min S (2+r/d).log2 ≤ 7*C := by unfold C; omega
    have h₁ : min b r ≤ h*(J+C) := by
      have ht := Nat.mod_lt (min b r) hh
      have he := Nat.mod_add_div (min b r) h
      have hm := Nat.mul_le_mul_left h hc
      unfold J
      rw [Nat.mul_add]
      omega
    have hm := Nat.mul_le_mul hr (Nat.add_le_add h₁ h₀)
    have hv : 3*R*(h*(J+C)+7*C) = 3*h*(R*J+R*C)+21*(R*C) := by grind
    rw [hv] at hm
    by_cases hd : D ≤ M
    · rw [Nat.min_eq_left hd,Nat.add_mul]
      omega
    · rw [Nat.min_eq_right (by omega : M ≤ D),Nat.add_mul]
      have ha := Nat.mul_le_mul_left (3*h) (show R*J+R*C ≤ 2*M by unfold M; omega)
      have hb : 3*h*(2*M) = 6*h*M := by grind
      rw [hb] at ha
      unfold M at *
      omega




theorem logloss (r d S : Nat) (hd : 1 ≤ d) :
    min S (2+r).log2 ≤ (d+2)*min S (2+r/d).log2 := by
  have hn : 2+r/d ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (by decide) _)
  have hl : 1 ≤ (2+r/d).log2 := (Nat.le_log2 hn).mpr (by simp)
  have hu : d ≤ 2^d := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h₁ : 2+r ≤ d*(2+r/d) := by
    rw [Nat.mul_add]
    have := Nat.mod_lt r hd
    have := Nat.mod_add_div r d
    omega
  have h₂ := Nat.le_trans h₁ (Nat.mul_le_mul hu (Nat.le_of_lt (Nat.lt_log2_self (n:=2+r/d))))
  rw [← Nat.pow_add] at h₂
  have h₃ : (2+r).log2 ≤ d + ((2+r/d).log2 + 1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_trans (Nat.log2_self_le (by omega)) h₂)
  by_cases hc : S ≤ (2+r/d).log2
  · rw [Nat.min_eq_left hc]
    exact Nat.le_trans (Nat.min_le_left _ _) (by rw [Nat.add_mul]; omega)
  · rw [Nat.min_eq_right (by omega : (2+r/d).log2 ≤ S),Nat.add_mul]
    have := Nat.mul_le_mul_left d hl
    omega

/-- One of two fixed arrays realises every labelling of a prefix of J
positions. h is a dyadic slot size and d is the exponent of two in w.
The seed statement explicitly records the denominator exponent multiplier. -/
theorem lower_9_7 (D S b r d : Nat) (hs : 4 ≤ S) (hd : 1 ≤ d)
    (hw : 2 ≤ w) (hh : 0 < h) (hk : 0 < K) (hK : (w : Rat)*K ≤ 2^h) :
    ∃ J, J ≤ D ∧
    min D (S*(min b r + min S (2+r).log2)) ≤ (d+2)*(21+6*h)*J ∧
    ((∃ R C, R+2 ≤ S ∧ ∀ f : Nat → Bool, ∃ a : Nat → Rat,
        (∀ i j : Nat, Grid r ((w : Rat)*(2^h : Rat)^j * a i)) ∧
        (∀ x, Grid b (readout w h R C a x)) ∧
        (∀ x, x < J → Rounding.Reads (readout w h R C a x) (f x) w K)) ∨
     (∃ R C, R+C+1 ≤ S ∧ 0 < C ∧
        (∀ j, j < C → ∀ p : Tree j, d*p.den ≤ r) ∧
        ∀ f : Nat → Bool, ∃ a : Nat → Int, ∀ x, x < J →
          Rounding.Reads ((output w R C a x : Int):Rat) (f x) w K)) := by
  obtain ⟨R,C,L,hc,h₁,h₂,hr,he,hN⟩ := combined_cells D S b r d h hs hh
  refine ⟨min D (max (R*C) (R*L)),Nat.min_le_left _ _,?_,?_⟩
  · rw [Nat.mul_assoc (d+2)]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ hN)
    by_cases h' : D ≤ S*(min b r + min S (2+r/d).log2)
    · rw [Nat.min_eq_left h',Nat.add_mul]
      omega
    rw [Nat.min_eq_right (Nat.le_of_not_ge h'), Nat.mul_left_comm]
    apply Nat.le_trans (Nat.min_le_right _ _)
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add]
    exact Nat.add_le_add (by rw [Nat.add_mul]; omega) (logloss r d S hd)
  · by_cases hm : R*C ≤ R*L
    · left
      refine ⟨R,L,h₂,?_⟩
      intro f
      obtain ⟨a,ha,hg,hf⟩ := precision_cells hw hh hk hK R L b r he f
      exact ⟨a,ha,hg,fun x hx => hf x (by omega)⟩
    · right
      refine ⟨R,C,h₁,hc,fun j hj p => Nat.le_trans (depth_bound hj d p) hr,?_⟩
      intro f
      obtain ⟨a,ha⟩ := (seed_cells hw hk d r R C hc hr f).2
      exact ⟨a,fun x hx => ha x (by omega)⟩



/-- Turn the denominator certificate of the seed array into an actual
local-ring assertion for arbitrary integer tree numerators. -/
theorem seed_local {u : Int} {d r j : Nat} (hw : w = 2^d*u) (hu : u%2 = 1)
    (p : Tree j) (hd : d*p.den ≤ r) (t : Int) :
    Local ((2 : Rat)^r * ((t : Rat) / (w : Rat)^p.den)) := by
  have ho (n : Nat) : u^n % 2 = 1 := by
    induction n with
    | zero => rw [Int.pow_zero]; decide
    | succ n ih => rw [Int.pow_succ,Int.mul_emod,hu,ih]; decide
  have hne : ((u^p.den : Int) : Rat) ≠ 0 := by
    have := ho p.den
    exact mt Rat.intCast_eq_zero_iff.mp (by omega)
  have hi : Local (((u^p.den : Int) : Rat)⁻¹) :=
    ⟨1,u^p.den,ho p.den,by rw [Rat.intCast_one,Rat.inv_mul_cancel _ hne]⟩
  have hn : (2:Rat)^(d*p.den) ≠ 0 := by
    rw [← Rat.zpow_natCast]
    exact Rat.ne_of_gt (Rat.zpow_pos (by decide))
  have he : (w:Rat)^p.den = 2^(d*p.den) * ((u^p.den : Int) : Rat) := by
    rw [← Rat.intCast_pow,hw,Int.mul_pow,Rat.intCast_mul,← Int.pow_mul,
      Rat.intCast_pow,Rat.intCast_ofNat]
  have hn' : (w : Rat)^p.den ≠ 0 := by
    rw [he]
    intro h
    have := congrArg (fun v => ((2:Rat)^(d*p.den))⁻¹ * v) h
    simp only [← Rat.mul_assoc,Rat.inv_mul_cancel _ hn,Rat.one_mul,Rat.mul_zero] at this
    exact hne this
  have ht := Rat.div_mul_cancel (a:=(t:Rat)) hn'
  rw [he] at ht
  have hf : (2:Rat)^r * ((t:Rat)/(w:Rat)^p.den) =
      (2:Rat)^(r-d*p.den) * (t:Rat) * ((u^p.den : Int):Rat)⁻¹ := by
    have hpow : (2:Rat)^r = 2^(r-d*p.den)*2^(d*p.den) := by
      rw [← Division.pow_sum,Nat.sub_add_cancel hd]
    have hv := Rat.mul_inv_cancel _ hne
    rw [hpow]
    grind
  rw [hf]
  exact ((Local.two.pow _).mul (Local.int t)).mul hi

end TensorLimits.Precision

