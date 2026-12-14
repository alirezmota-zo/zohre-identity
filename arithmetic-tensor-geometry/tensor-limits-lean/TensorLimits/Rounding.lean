import TensorLimits.Depth
import TensorLimits.Signatures
import TensorLimits.Expansion

/-!
The binary rounding polynomial of Sections 9.3 and 10.
The proof pairs consecutive factors in a falling factorial. Exactly one
factor in each pair contributes a factor of two. The remaining factors
form an odd unit. This works directly over odd-denominator rationals
and for negative grid numerators.
-/

namespace TensorLimits.Rounding
open TensorLimits.Depth TensorLimits.Signatures

/-- Generalised binomial coefficient, in the falling-factorial convention. -/
def binom (x : Rat) : Nat → Rat
 | 0 => 1
 | n+1 => binom x n * (x - (n : Rat)) / ((n+1 : Nat) : Rat)

theorem binom_mul (x : Rat) (n : Nat) :
    binom x (n+1) * ((n+1 : Nat) : Rat) = binom x n * (x-(n : Rat)) := by
  rw [binom,Rat.div_mul_cancel (mt Rat.natCast_eq_zero_iff.mp (by omega : n+1 ≠ 0))]

theorem binom_one (x : Rat) : binom x 1 = x := by
  have h := binom_mul x 0
  change binom x 1 * 1 = 1 * (x - 0) at h
  grind

private theorem cancel {a b t : Rat} (ht : t ≠ 0) (h : a*t = b*t) : a = b := by
  have hh := congrArg (fun w => w*t⁻¹) h
  simpa only [Rat.mul_assoc,Rat.mul_inv_cancel _ ht,Rat.mul_one] using hh

private theorem local_nat (n : Nat) : Local (n : Rat) := Local.int (n : Int)

private theorem local_neg {x : Rat} (hx : Local x) : Local (-x) := by
  have h : -x = ((-1 : Int) : Rat)*x := by
    rw [Rat.intCast_neg,Rat.intCast_one]
    grind
  rw [h]
  exact (Local.int _).mul hx

theorem odd_unit {x : Rat} (hx : Local x) (n : Nat) :
    ∃ w, Local w ∧ (1+2*w) * ((2*n+1 : Nat) : Rat) = 1 + 2*x := by
  let d := ((2*n+1 : Nat) : Rat)
  have hne : d ≠ 0 := mt Rat.natCast_eq_zero_iff.mp (by omega : 2*n+1 ≠ 0)
  have hi : Local d⁻¹ :=
    ⟨1,((2*n+1 : Nat) : Int),by omega,by rw [Rat.intCast_one,Rat.intCast_natCast]; exact Rat.inv_mul_cancel _ hne⟩
  refine ⟨(x + -(n : Rat))*d⁻¹,(hx.add (local_neg (local_nat n))).mul hi,?_⟩
  have he : d = 2*(n : Rat)+1 := by simp [d,Rat.natCast_add,Rat.natCast_mul]
  change (1 + 2 * ((x + -(n : Rat)) * d⁻¹)) * d = _
  rw [Rat.add_mul,Rat.mul_assoc (2 : Rat),Rat.mul_assoc _ d⁻¹ d,
    Rat.inv_mul_cancel _ hne,Rat.mul_one,he]
  grind

theorem pair_identity (x y : Rat) (k : Nat) (h : x = 2*y ∨ x = 2*y + 1) :
    ∃ w, (Local y → Local w) ∧
      (x-((2*k : Nat) : Rat)) * (x-((2*k+1 : Nat) : Rat)) =
        (y-(k : Rat)) * 2 * (1 + 2*w) := by
  rcases h with rfl | rfl
  · refine ⟨y + -(k : Rat) + -1, fun hy =>
      (hy.add (local_neg (local_nat k))).add (local_neg Local.one),?_⟩
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  · refine ⟨y + -(k : Rat), fun hy => hy.add (local_neg (local_nat k)),?_⟩
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind

theorem pair_step (x y : Rat) (hy : Local y) (h : x = 2*y ∨ x = 2*y + 1) (k : Nat) :
    ∃ u, Local u ∧
      binom x (2*(k+1)) * ((k+1 : Nat) : Rat) = binom x (2*k) * (y-k) * (1 + 2*u) := by
  obtain ⟨w,hw,he⟩ := pair_identity x y k h
  obtain ⟨u,hu,hd⟩ := odd_unit (hw hy) k
  refine ⟨u,hu,?_⟩
  apply cancel (mt Rat.natCast_eq_zero_iff.mp (by omega : 2*k+1 ≠ 0))
  apply cancel (by decide : (2 : Rat) ≠ 0)
  have hk : ((k+1 : Nat) : Rat) * 2 = ((2*k+1+1 : Nat) : Rat) := by
    rw [← Rat.natCast_ofNat,← Rat.natCast_mul,Rat.natCast_inj]
    omega
  rw [show 2*(k+1) = 2*k+1+1 by omega]
  calc
    _ = binom x (2*k+1+1) * ((2*k+1+1 : Nat) : Rat) * ((2*k+1 : Nat) : Rat) := by
      rw [← hk]
      grind
    _ = binom x (2*k+1) * ((2*k+1 : Nat) : Rat) * (x-((2*k+1 : Nat):Rat)) := by
      rw [binom_mul]
      grind
    _ = binom x (2*k) * ((x-((2*k : Nat):Rat))*(x-((2*k+1 : Nat):Rat))) := by
      rw [binom_mul,Rat.mul_assoc]
    _ = _ := by rw [he,←hd]; grind


theorem paired (x y : Rat) (hy : Local y) (h : x = 2*y ∨ x = 2*y + 1) (k : Nat) :
    ∃ u, Local u ∧ binom x (2*k) = binom y k * (1 + 2*u) := by
  induction k with
  | zero =>
    refine ⟨0,Local.zero,?_⟩
    simp [binom,Rat.add_zero]
  | succ k ih =>
    obtain ⟨v,hv,he⟩ := ih
    obtain ⟨w,hw,hd⟩ := pair_step x y hy h k
    refine ⟨v+w+2*(v*w),(hv.add hw).add (Local.two.mul (hv.mul hw)),?_⟩
    apply cancel (mt Rat.natCast_eq_zero_iff.mp (by omega : k+1 ≠ 0))
    rw [hd,he]
    have h₁ := binom_mul y k
    rw [Rat.mul_comm (binom y (k+1)),Rat.mul_assoc _ (binom y (k+1)), h₁]
    grind

theorem binary_digit (e : Nat) (n : Int) (z : Rat) (hz : Local z) :
    Agree (binom ((n : Rat) + 2^(e+1)*z) (2^e)) (((n / 2^e : Int)) : Rat) := by
  induction e generalizing n with
  | zero =>
    rw [Nat.pow_zero,binom_one,Rat.pow_one,Int.pow_zero,Int.ediv_one]
    exact ⟨z,hz,rfl⟩
  | succ e ih =>
    let y : Rat := ((n/2 : Int) : Rat) + 2^(e+1)*z
    let x : Rat := (n : Rat) + 2^(e+1+1)*z
    have hy : Local y := (Local.int _).add ((Local.two.pow _).mul hz)
    have hx : x = 2*y ∨ x = 2*y + 1 := by
      have hd : n = 2*(n/2) + n%2 := by omega
      have hv := congrArg (fun t : Int => (t : Rat)) hd
      simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at hv
      unfold x y
      rw [Rat.pow_succ (2 : Rat) (e+1)]
      rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h
      · left
        rw [h,Rat.intCast_zero] at hv
        grind
      · right
        rw [h,Rat.intCast_one] at hv
        grind
    obtain ⟨u,hu,hb⟩ := paired x y hy hx (2^e)
    have hi : Agree (binom y (2^e)) ((((n/2)/2^e : Int)) : Rat) := ih (n/2)
    have hloc := hi.local_of (Local.int _)
    rw [Nat.pow_succ,Nat.mul_comm,Int.pow_succ,Int.mul_comm,
      ← Int.ediv_ediv_of_nonneg (by decide : (0:Int) ≤ 2)]
    apply Agree.trans _ hi
    change Agree (binom x (2*2^e)) _
    refine ⟨binom y (2^e)*u,hloc.mul hu,?_⟩
    rw [hb]
    grind



theorem agreeing_parity {x : Rat} {r : Int} (h : Agree x (r : Rat)) :
    Parity x (r % 2) := by
  obtain ⟨t,⟨a,d,hd,ht⟩,hx⟩ := h
  refine ⟨d,d*r+2*a,hd,?_,?_⟩
  · rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat]
    grind
  · rw [Int.add_emod,Int.mul_emod d,hd,Int.mul_emod 2]
    omega

theorem binom_parity (e : Nat) (n : Int) :
    Parity (binom (n : Rat) (2^e)) ((n/2^e)%2) := by
  have h := binary_digit e n 0 Local.zero
  rw [Rat.mul_zero,Rat.add_zero] at h
  exact agreeing_parity h

theorem scaled_floor (q : Rat) (m n : Int) (hm : 0 < m) (he : (m : Rat)*q = (n : Rat)) :
    q.floor = n/m := by
  have hm' := Rat.intCast_pos.mpr hm
  have h₁ : q.floor ≤ n/m := by
    rw [Int.le_ediv_iff_mul_le hm,← Rat.intCast_le_intCast,Rat.intCast_mul,←he,Rat.mul_comm (m:Rat)]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.floor_le q) (Rat.le_of_lt hm')
  have h₂ : n/m < q.floor + 1 := by
    rw [Int.ediv_lt_iff_lt_mul hm,← Rat.intCast_lt_intCast,Rat.intCast_mul,←he,Rat.mul_comm (m:Rat)]
    exact Rat.mul_lt_mul_of_pos_right (Rat.lt_floor_add_one q) hm'
  omega

def H : Nat → Rat → Rat
  | 0, x => x
  | e+1, x => binom (2^(e+1)*x + 2^e) (2^(e+1))

theorem H_agree {q x : Rat} {e : Nat} (hg : Grid e q) (ha : Agree x q) :
    Agree (H e x) (((q+1/2).floor : Int) : Rat) := by
  obtain ⟨n,hn⟩ := hg
  cases e with
  | zero =>
    rw [Rat.pow_zero,Rat.one_mul] at hn
    have h : ((1 : Rat)/2).floor = 0 := by
      have h₀ : ((2:Int):Rat)*(1/2) = ((1:Int):Rat) := by
        rw [Rat.intCast_ofNat,Rat.intCast_one,Rat.mul_comm,Rat.div_mul_cancel (by decide)]
      exact scaled_floor _ 2 1 (by decide) h₀
    rw [hn,Rat.add_comm,round_shift,h,Int.zero_add,←hn,H]
    exact ha
  | succ e =>
    obtain ⟨z,hz,ha⟩ := ha
    let r := n + 2^e
    have ht : ((r : Int) : Rat) = (n : Rat) + 2^e := by
      dsimp [r]
      rw [Rat.intCast_add,Rat.intCast_pow,Rat.intCast_ofNat]
    have he : (((2^(e+1) : Int)) : Rat) * (q+1/2) = (r : Rat) := by
      rw [Rat.intCast_pow,Rat.intCast_ofNat,Rat.mul_add,hn,ht,Rat.pow_succ]
      have h' := Rat.div_mul_cancel (a:=1) (by decide : (2:Rat) ≠ 0)
      grind
    have hf := scaled_floor _ _ _ (Int.pow_pos (by decide : (0:Int) < 2)) he
    have hx : (2:Rat)^(e+1)*x + 2^e = (r : Rat) + 2^(e+1+1) * z := by
      rw [ha,ht,← hn,Rat.pow_succ (2 : Rat) (e+1)]
      grind
    rw [H,hf,hx]
    exact binary_digit (e+1) r z hz

theorem H_parity {q x : Rat} {e : Nat} (hg : Grid e q) (ha : Agree x q) :
    Local (H e x) ∧ Parity (H e x) (roundedParity q) := by
  have h := H_agree hg ha
  exact ⟨h.local_of (Local.int _),agreeing_parity h⟩


variable {I : Type}

/-- A straight-line polynomial expression for the binomial function. -/
def binomPoly (P : Poly I) : Nat → Poly I
  | 0 => .c 1
  | n+1 => .mul (.mul (binomPoly P n) (.add P (.c (-(n : Rat)))))
      (.c (((n+1 : Nat) : Rat)⁻¹))

theorem binomPoly_eval (P : Poly I) (z : I → Rat) (n : Nat) :
    (binomPoly P n).eval z = binom (P.eval z) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binomPoly,binom]
    simp only [Poly.eval,ih,Rat.sub_eq_add_neg,Rat.div_def]

theorem binomPoly_wdeg (P : Poly I) (w : I → Nat) (n : Nat) :
    (binomPoly P n).wdeg w = n * P.wdeg w := by
  induction n with
  | zero => simp [binomPoly,Poly.wdeg]
  | succ n ih =>
    simp [binomPoly,Poly.wdeg,ih,Nat.succ_mul]

def rounding : Nat → Poly I → Poly I
  | 0, P => P
  | e+1, P => binomPoly (.add (.mul (.c (2^(e+1))) P) (.c (2^e))) (2^(e+1))

theorem rounding_eval (e : Nat) (P : Poly I) (z : I → Rat) :
    (rounding e P).eval z = H e (P.eval z) := by
  cases e with
  | zero => rfl
  | succ e => rw [rounding,binomPoly_eval]; rfl

theorem rounding_wdeg (e : Nat) (P : Poly I) (w : I → Nat) :
    (rounding e P).wdeg w = 2^e * P.wdeg w := by
  cases e with
  | zero => simp [rounding]
  | succ e => simp [rounding,binomPoly_wdeg,Poly.wdeg]

theorem rounding_parity {e : Nat} {P : Poly I} {q : Rat} {z : I → Rat}
    (hg : Grid e q) (ha : Agree (P.eval z) q) :
    Parity ((rounding e P).eval z) (roundedParity q) := by
  rw [rounding_eval]
  exact (H_parity hg ha).2

theorem correct_bit {q : Rat} {b w g : Int} (hw : w % 2 = 0)
    (h₁ : -1/2 ≤ q-((b+w*g : Int) : Rat))
    (h₂ : q-((b+w*g : Int) : Rat) < 1/2) :
    roundedParity q = b % 2 := by
  have hh : ((1:Rat)/2)*2 = 1 := Rat.div_mul_cancel (by decide)
  have hm : (-(1:Rat)/2)*2 = -1 := Rat.div_mul_cancel (by decide)
  have hl : b+w*g ≤ (q+1/2).floor := by
    rw [Rat.le_floor_iff]
    grind
  have hu : (q+1/2).floor < b+w*g+1 := by
    rw [Rat.floor_lt_iff,Rat.intCast_add,Rat.intCast_one]
    grind
  unfold roundedParity
  rw [show (q+1/2).floor = b+w*g by omega,Int.add_emod,Int.mul_emod,hw]
  omega


def extension (q : Rat) : Bool := decide (roundedParity q = 1)

theorem extension_val (q : Rat) :
    (if extension q then (1 : Int) else 0) = roundedParity q := by
  unfold extension roundedParity
  split
  next h => exact (of_decide_eq_true h).symm
  next h =>
    have he : ¬(q+1/2).floor % 2 = 1 := fun e => h (decide_eq_true e)
    omega

def Reads (q : Rat) (b : Bool) (w : Int) (K : Rat) :=
  ∃ g : Int, -(1/K) ≤ q-(((if b then 1 else 0)+w*g : Int) : Rat) ∧
     q-(((if b then 1 else 0)+w*g : Int) : Rat) ≤ 1/K

theorem extends_reading {q : Rat} {b : Bool} {w : Int} {K : Rat}
    (hw : w % 2 = 0) (hk : 2 < K) (h : Reads q b w K) : extension q = b := by
  obtain ⟨g,h₁,h₂⟩ := h
  have hk' : 0 < K := by grind
  have h' : 1/K < (1:Rat)/2 := by
    rw [Rat.div_lt_iff hk']
    have hh : (1/(2:Rat))*2 = 1 := Rat.div_mul_cancel (by decide)
    have hp : 0 < (1:Rat)/2 := by grind
    have he := Rat.mul_lt_mul_of_pos_right hk hp
    grind
  have hm : (-(1:Rat)/2)*2 = -1 := Rat.div_mul_cancel (by decide)
  have hp : ((1:Rat)/2)*2 = 1 := Rat.div_mul_cancel (by decide)
  have he := correct_bit (q:=q) (b:=if b then 1 else 0) (g:=g) hw (by grind) (by grind)
  unfold extension
  rw [he]
  cases b <;> decide

variable {X A : Type} {W : (I → Nat) → Nat → Prop}
    {is : List I} {u : X → I → Rat} {z : X → Rat} {d : Nat}

theorem weighted_constant (hr : WeightRules W) (c : Rat) :
    Weighted W is u d (fun _ => c) := by
  have h := Weighted.term (is:=is) (u:=u) (hr.mono hr.unit (Nat.zero_le d))
  simpa only [powerProduct_zero,Rat.mul_one] using h.smul c

theorem binom_weighted (hr : WeightRules W) (hz : Weighted W is u d z) (k : Nat) :
    Weighted W is u (k*d) (fun x => binom (z x) k) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact weighted_constant hr 1
  | succ k ih =>
    rw [Nat.succ_mul]
    have h := ih.mul hr (hz.sub (weighted_constant hr (k : Rat)))
    have ht := h.smul (((k+1 : Nat) : Rat)⁻¹)
    simp only [binom,Rat.div_def]
    simpa only [Rat.mul_comm (((k+1 : Nat) : Rat)⁻¹)] using ht

theorem H_weighted (hr : WeightRules W) (hz : Weighted W is u d z) (e : Nat) :
    Weighted W is u (2^e*d) (fun x => H e (z x)) := by
  cases e with
  | zero => simpa only [H,Nat.pow_zero,Nat.one_mul] using hz
  | succ e =>
    exact binom_weighted hr ((hz.smul (2^(e+1))).add (weighted_constant hr (2^e))) _

def rescale (W : (I → Nat) → Nat → Prop) (k : Nat) (m : I → Nat) (n : Nat) :=
  W m (n*k)

theorem rescale_rules (hr : WeightRules W) (k : Nat) : WeightRules (rescale W k) where
  unit := by rw [rescale,Nat.zero_mul]; exact hr.unit
  mul {a b r s} h₁ h₂ := by rw [rescale,Nat.add_mul]; exact hr.mul h₁ h₂
  mono h he := hr.mono h (Nat.mul_le_mul_right _ he)

theorem rescale_weighted (h : Weighted W is u d z) :
    Weighted (rescale W d) is u 1 z := by
  induction h with
  | term he => exact Weighted.term (by rw [rescale,Nat.one_mul]; exact he)
  | add _ _ hp hq => exact hp.add hq
  | smul c _ hp => exact hp.smul c


/-- Bound the number of distinct rounded extensions on a sample by a list
of allowed monomials. Grid points include every unreadable position. -/
theorem extension_count (e v : Nat) (s : List X) (cs : List A)
    (P F : A → X → Rat) (hr : WeightRules W)
    (hp : ∀ a, Weighted W is u d (P a))
    (hg : ∀ a, ∀ x ∈ s, Grid e (F a x))
    (ha : ∀ a, ∀ x ∈ s, Agree (P a x) (F a x))
    (hd : (s.map (word (fun a x => extension (F a x)) cs)).Nodup)
    (E : List (I → Nat)) (hE : ∀ m, W m (v*(2^e*d)) → m ∈ E)
    (hv : s.length ≤ 2^v) :
    s.length ≤ E.length := by
  apply weighted_parity_bound (rescale_rules hr (2^e*d))
    (fun a => rescale_weighted (H_weighted hr (hp a) e)) _ hd E hE hv
  intro a x hx
  rw [extension_val]
  exact (H_parity (hg a x hx) (ha a x hx)).2

/-- The direct ordinary-degree version of the previous result. -/
theorem ordinary_count (e v : Nat) (s : List X) (cs : List A)
    (P F : A → X → Rat) (hi : ∀ i, i ∈ is)
    (hp : ∀ a, Weighted (ordinary is d) is u 1 (P a))
    (hg : ∀ a, ∀ x ∈ s, Grid e (F a x))
    (ha : ∀ a, ∀ x ∈ s, Agree (P a x) (F a x))
    (hd : (s.map (word (fun a x => extension (F a x)) cs)).Nodup)
    (hv : s.length ≤ 2^v) :
    s.length ≤ simplexCard is.length (d*(v*2^e)) := by
  classical
  rw [← simplex_length is (d*(v*2^e))]
  apply extension_count e v s cs P F (ordinary_rules is d) hp hg ha hd _ _ hv
  intro m hm
  rw [Nat.mul_one] at hm
  exact simplex_mem is _ m hm (fun j hj => (hj (hi j)).elim)

/-- Positive and negative grid points, with arbitrary integral-at-two
perturbations of the compiled rational polynomial. -/
theorem rounded_extension (e : Nat) (P : Poly I) (z : I → Rat) (q : Rat)
    (hg : Grid e q) (ha : Agree (P.eval z) q) :
    (∀ w : I → Nat, (rounding e P).wdeg w = 2^e * P.wdeg w) ∧
    Parity ((rounding e P).eval z) (if extension q then 1 else 0) ∧
    ∀ (b : Bool) (w : Int) (K : Rat), w % 2 = 0 → 2 < K → Reads q b w K →
      extension q = b := by
  rw [extension_val]
  exact ⟨rounding_wdeg e P, rounding_parity hg ha, fun _ _ _ hw hk h => extends_reading hw hk h⟩



section Graph
open TensorLimits.Records
variable {V E : Type} {g : Graph V E I}

def Bounded (Q : Profile g) (Ts : List (Tree E I)) (r : Nat) :=
  ∀ s ∈ Ts, Alive g Q.live s → -(r : Int) ≤ mass (weight g Q.m) s

theorem graph_degree (Q : Profile g) (Ts : List (Tree E I)) (k : Tree E I → Rat) (r : Nat)
    (hr : Bounded Q Ts r) :
    (compile Q Ts k).wdeg (fun _ => 1) ≤ r := by
  unfold compile
  induction Ts with
  | nil => exact Nat.zero_le _
  | cons s Ts ih =>
    apply Nat.max_le.mpr
    refine ⟨?_,ih (fun t ht => hr t (by simp [ht]))⟩
    unfold piece
    split
    next h =>
      simp only [Poly.wdeg,Nat.zero_add]
      apply approx_wdeg
      intro i _
      have := hr s (by simp) h.1
      rw [Nat.one_mul]
      omega
    next => exact Nat.zero_le _

theorem graph_local (Q : Profile g) (Ts : List (Tree E I)) (k : Tree E I → Rat)
    (hk : ∀ s, Local (k s)) (z : I → Rat) (hz : ∀ i, Local (z i)) (r : Nat)
    (hr : Bounded Q Ts r) :
    Local ((2 : Rat)^r * Records.eval Q Ts k z) := by
  unfold Records.eval
  induction Ts with
  | nil => rw [sum,Rat.mul_zero]; exact Local.zero
  | cons s Ts ih =>
    rw [sum,Rat.mul_add]
    apply Local.add _ (ih (fun t ht => hr t (by simp [ht])))
    unfold value
    split
    next h =>
      have he := hr s (by simp) h
      unfold term
      rw [← Rat.zpow_natCast,← Rat.mul_assoc, Rat.mul_comm _ (k s),
        Rat.mul_assoc,← Rat.mul_assoc _ _ (units z _),
        ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
      exact (hk s).mul ((Local.two.zpow _ (by omega)).mul (units_local z hz _))
    next => rw [Rat.mul_zero]; exact Local.zero

theorem graph_extension (P Q : Profile g) (hs : SameRecord P Q)
    (Ts : List (Tree E I)) (ht : ∀ s ∈ Ts, Good g g.root s)
    (k : Tree E I → Rat) (hk : ∀ s, Local (k s)) (z : I → Rat) (hz : ∀ i, Local (z i))
    (b r : Nat) (hr : Bounded Q Ts r) (hg : Grid b (Records.eval Q Ts k z)) :
    let e := min b r
    let q := Records.eval Q Ts k z
    let F := rounding e (compile P Ts k)
    Grid e q ∧ F.wdeg (fun _ => 1) ≤ 2^e*r ∧
    Parity (F.eval z) (if extension q then 1 else 0) ∧
    ∀ (i : Bool) (w : Int) (K : Rat), w % 2 = 0 → 2 < K → Reads q i w K →
      extension q = i := by
  have he := hg.reduce (graph_local Q Ts k hk z hz r hr)
  have h := rounded_extension _ _ _ _ he (compile_agrees P Q hs Ts ht k hk z hz)
  refine ⟨he,?_,h.2⟩
  rw [h.1, compile_eq P Q hs Ts ht]
  exact Nat.mul_le_mul_left _ (graph_degree Q Ts k _ hr)




theorem bounded_of_valuation (G : DAG g) (Q : Profile g) (k : E → Rat)
    (hk : ∀ e, Valuation (k e) 0) (x z : I → Rat) (h : Represents Q x z)
    (hz : ∀ i, Local (z i)) (r : Nat)
    (hr : ∀ s, Good g g.root s → ∀ j, Valuation (product (atomValue g k x) s) j → -(r:Int) ≤ j) :
    Bounded Q (expansions G) r := by
  intro s hs hl
  exact hr s (expansions_good G s hs) _ (tree_valuation Q k hk x z h hz s hl)

/-- The extension polynomial for a masked DAG. The valuation hypothesis is
on the genuine expansion products with masks omitted. The grid hypothesis
is on the actual output of the masked circuit. -/
theorem masked_extension (G : DAG g) (Q : Profile g) (k : E → Rat)
    (hk : ∀ e, Valuation (k e) 0) (x z : I → Rat) (h : Represents Q x z)
    (hz : ∀ i, Local (z i)) (b r : Nat)
    (hr : ∀ s, Good g g.root s → ∀ j, Valuation (product (atomValue g k x) s) j → -(r:Int) ≤ j)
    (P : Profile g) (hs : SameRecord P Q)
    (mask : E → Bool) (f : V → Rat)
    (hf : Circuit G (fun e => if mask e then k e else 0) x f)
    (hg : Grid b (f g.root)) :
    let e := min b r
    let u := fun e => if mask e then k e else 0
    let F := rounding e (compile P (expansions G) (product (atomUnit u)))
    Grid e (f g.root) ∧ F.wdeg (fun _ => 1) ≤ 2^e*r ∧
    Parity (F.eval z) (if extension (f g.root) then 1 else 0) ∧
    ∀ (i : Bool) (w : Int) (K : Rat), w % 2 = 0 → 2 < K → Reads (f g.root) i w K →
      extension (f g.root) = i := by
  let u := fun e => if mask e then k e else 0
  have he : Records.eval Q (expansions G) (product (atomUnit u)) z = f g.root := by
    rw [eval_eq Q u x z h,expansions,expansion_value G u x f hf _ _ (by omega)]
  rw [← he]
  exact graph_extension P Q hs (expansions G) (expansions_good G) (product (atomUnit u))
    (unit_local u (mask_local k hk mask)) z hz b r
    (bounded_of_valuation G Q k hk x z h hz r hr) (he.symm ▸ hg)

end Graph

end TensorLimits.Rounding

