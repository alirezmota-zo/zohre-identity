
import Std
/-!
The two rational maps in Lemma 7.2.  The prime hypothesis uses its
divisibility formulation, so no construction of a p-adic field is needed.
All congruences are in the localisation of the integers at p.
-/
namespace TensorLimits.LocalRatios

structure Prime (p : Int) : Prop where
  gt : 1 < p
  split : ∀ {x y : Int}, p ∣ x*y → p ∣ x ∨ p ∣ y

def Integral (p : Int) (q : Rat) : Prop :=
  ∃ a d : Int, ¬ p ∣ d ∧ q * (d : Rat) = (a : Rat)

def Cong (p : Int) (a : Nat) (x y : Rat) : Prop :=
  ∃ t, Integral p t ∧ x - y = (p : Rat)^a * t

variable {p : Int} {x y : Rat} {a : Nat}

theorem Prime.nonzero (hp : Prime p) : (p : Rat) ≠ 0 :=
  mt Rat.intCast_eq_zero_iff.mp (by have := hp.gt; omega)

theorem Prime.no_one (hp : Prime p) : ¬ p ∣ 1 := by
  intro h
  have := hp.gt
  have := Int.le_of_dvd (by decide : (0 : Int) < 1) h
  omega

theorem Prime.product {s t : Int} (hp : Prime p) (hs : ¬p ∣ s) (ht : ¬p ∣ t) :
    ¬p ∣ s*t := fun h => (hp.split h).elim hs ht

theorem Integral.int (hp : Prime p) (n : Int) : Integral p (n : Rat) :=
  ⟨n,1,hp.no_one,by simp⟩

theorem Integral.one (hp : Prime p) : Integral p 1 := by simpa using int hp 1

theorem Integral.zero (hp : Prime p) : Integral p 0 := by simpa using int hp 0

theorem Integral.add (hp : Prime p) (hx : Integral p x) (hy : Integral p y) :
    Integral p (x+y) := by
  obtain ⟨a,d,hd,he⟩ := hx
  obtain ⟨b,e,hb,hg⟩ := hy
  refine ⟨a*e+b*d, d*e,hp.product hd hb,?_⟩
  simp only [Rat.intCast_mul,Rat.intCast_add]
  grind

theorem Integral.mul (hp : Prime p) (hx : Integral p x) (hy : Integral p y) :
    Integral p (x*y) := by
  obtain ⟨a,d,hd,he⟩ := hx
  obtain ⟨b,e,hb,hg⟩ := hy
  refine ⟨a*b,d*e,hp.product hd hb,?_⟩
  simp only [Rat.intCast_mul]
  grind

theorem Integral.neg (hx : Integral p x) : Integral p (-x) := by
  obtain ⟨a,d,hd,h⟩ := hx
  exact ⟨-a,d,hd,by rw [Rat.intCast_neg]; grind⟩

theorem Integral.sub (hp : Prime p) (hx : Integral p x) (hy : Integral p y) :
    Integral p (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact hx.add hp hy.neg

theorem not_dvd_ne {d : Int} (h : ¬ p ∣ d) : (d : Rat) ≠ 0 := by
  intro he
  have he' := Rat.intCast_eq_zero_iff.mp he
  exact h (he' ▸ Int.dvd_zero _)

theorem cancel {x y z : Rat} (hz : z ≠ 0) (h : x*z = y*z) : x = y := by
  have := congrArg (fun w => w * z⁻¹) h
  simpa only [Rat.mul_assoc, Rat.mul_inv_cancel _ hz, Rat.mul_one] using this



/-- Either x is integral or its inverse belongs to p Z_(p). -/
theorem fraction_split (hp : Prime p) (x : Rat) (n d : Int)
    (hd : d ≠ 0) (h : x * (d : Rat) = (n : Rat)) :
    Integral p x ∨ ∃ t, Integral p t ∧ x * ((p : Rat) * t) = 1 := by
  by_cases hpd : p ∣ d
  · obtain ⟨v,hv⟩ := hpd
    have hv' : v ≠ 0 := by intro h₀; simp [h₀] at hv; contradiction
    rw [hv,Rat.intCast_mul] at h
    by_cases hpn : p ∣ n
    · obtain ⟨u,hu⟩ := hpn
      rw [hu,Rat.intCast_mul] at h
      exact fraction_split hp x u v hv' (cancel hp.nonzero (by grind))
    · have hn := not_dvd_ne hpn
      have hq : (v : Rat) / (n : Rat) * (n : Rat) = (v : Rat) := Rat.div_mul_cancel hn
      exact Or.inr ⟨(v : Rat) / (n : Rat),⟨v,n,hpn,hq⟩,cancel hn (by grind)⟩
  · exact Or.inl ⟨n,d,hpd,h⟩
termination_by d.natAbs
decreasing_by
  rw [hv,Int.natAbs_mul]
  have h₁ : 2 ≤ p.natAbs := by have := hp.gt; omega
  have h₂ := Int.natAbs_pos.mpr hv'
  have := Nat.mul_le_mul_right v.natAbs h₁
  omega

theorem integral_or_inverse (hp : Prime p) (x : Rat) :
    Integral p x ∨ ∃ t, Integral p t ∧ x * ((p : Rat) * t) = 1 := by
  have hd : (x.den : Int) ≠ 0 := by have := x.den_nz; omega
  apply fraction_split hp x x.num x.den hd
  have h := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div] at h
  exact (congrArg (fun w => w * ((x.den : Int) : Rat)) h.symm).trans
    (Rat.div_mul_cancel (mt Rat.intCast_eq_zero_iff.mp hd))

theorem Integral.unit (hx : Integral p x) :
    1 + (p : Rat)*x ≠ 0 ∧ Integral p ((1 + (p : Rat)*x)⁻¹) := by
  obtain ⟨n,d,hd,he⟩ := hx
  have hnd : ¬ p ∣ d + p*n := by
    intro h
    have h' := Int.dvd_sub h (Int.dvd_mul_right p n)
    exact hd (by simpa using h')
  have hne := not_dvd_ne hnd
  have he' : (1 + (p : Rat)*x)*(d : Rat) = ((d + p*n : Int) : Rat) := by
    rw [Rat.intCast_add,Rat.intCast_mul]
    grind
  have hn : 1 + (p : Rat)*x ≠ 0 := by
    intro h
    rw [h,Rat.zero_mul] at he'
    exact hne he'.symm
  exact ⟨hn, d, d+p*n,hnd,by rw [← he',← Rat.mul_assoc, Rat.inv_mul_cancel _ hn,Rat.one_mul]⟩

theorem cannot_be_one (hx : Integral p x) : (p : Rat)*x ≠ 1 := by
  intro h
  have := hx.neg.unit.1
  apply this
  grind

theorem Cong.not_zero_one (p : Int) : ¬ Cong p 1 1 0 := by
  rintro ⟨t,ht,h⟩
  rw [show (1 : Rat)-0 = 1 by grind,Rat.pow_one] at h
  exact cannot_be_one ht h.symm


theorem Cong.refl (hp : Prime p) (a : Nat) (x : Rat) : Cong p a x x :=
  ⟨0,Integral.zero hp,by grind⟩

theorem Cong.symm (h : Cong p a x y) : Cong p a y x := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨-t,ht.neg, by grind⟩

theorem Cong.trans {z : Rat} (hp : Prime p) (h : Cong p a x y) (h' : Cong p a y z) :
    Cong p a x z := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨u,hu,h'⟩ := h'
  exact ⟨t+u, ht.add hp hu,by grind⟩

theorem Cong.scale {t : Rat} (hp : Prime p) (h : Cong p a x y) (ht : Integral p t) :
    Cong p a (x*t) (y*t) := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s*t,hs.mul hp ht,by grind⟩

def gate (p : Int) (x : Rat) : Rat := (1 + (p : Rat)*(x*x))⁻¹
def code (p : Int) (x : Rat) : Rat := x * gate p x

theorem gate_id (hp : Prime p) (hx : Integral p x) :
    gate p x * (1 + (p : Rat)*(x*x)) = 1 :=
  Rat.inv_mul_cancel _ (hx.mul hp hx).unit.1

theorem gate_integral (hp : Prime p) (hx : Integral p x) : Integral p (gate p x) :=
  (hx.mul hp hx).unit.2

theorem gate_open (hp : Prime p) (hx : Integral p x) : Cong p 1 (gate p x) 1 := by
  have hg := gate_id hp hx
  refine ⟨-(gate p x * (x*x)),((gate_integral hp hx).mul hp (hx.mul hp hx)).neg,?_⟩
  rw [Rat.pow_one]
  grind

theorem inverse_form {t : Rat} (hp : Prime p) (ht : Integral p t)
    (he : x*((p : Rat)*t) = 1) :
    gate p x = (p : Rat) * (t * t * gate p t) ∧ code p x = code p t := by
  have h₁ : ((p : Rat) * (t * t * gate p t)) * (1 + (p : Rat)*(x*x)) = 1 := by
    have h := gate_id hp ht
    have h₂ : (p : Rat) * t * x = 1 := by grind
    have h₃ : (p : Rat)*t*x * ((p : Rat)*t*x) = 1 := by rw [h₂,Rat.mul_one]
    grind
  have hn : 1 + (p : Rat)*(x*x) ≠ 0 := by
    intro h
    rw [h,Rat.mul_zero] at h₁
    exact absurd h₁ (by decide)
  have hg : gate p x = (p : Rat) * (t * t * gate p t) :=
    cancel hn ((Rat.inv_mul_cancel _ hn).trans h₁.symm)
  refine ⟨hg, ?_⟩
  unfold code
  rw [hg]
  grind

/-- In particular neither map has a pole at a rational argument. -/
theorem maps_integral (hp : Prime p) (x : Rat) :
    Integral p (gate p x) ∧ Integral p (code p x) := by
  rcases integral_or_inverse hp x with hx | ⟨t,ht,he⟩
  · exact ⟨gate_integral hp hx,hx.mul hp (gate_integral hp hx)⟩
  · obtain ⟨hg,hc⟩ := inverse_form hp ht he
    rw [hg,hc]
    exact ⟨(Integral.int hp p).mul hp ((ht.mul hp ht).mul hp (gate_integral hp ht)),
      ht.mul hp (gate_integral hp ht)⟩

theorem gate_closed (hp : Prime p) (hx : ¬ Integral p x) : Cong p 1 (gate p x) 0 := by
  obtain ⟨t,ht,he⟩ := (integral_or_inverse hp x).resolve_left hx
  refine ⟨t*t*gate p t,(ht.mul hp ht).mul hp (gate_integral hp ht),?_⟩
  rw [(inverse_form hp ht he).1, Rat.pow_one]
  grind


theorem gate_detects (hp : Prime p) (x : Rat) :
    Cong p 1 (gate p x) 1 ↔ Integral p x := by
  refine ⟨fun h => ?_,gate_open hp⟩
  by_cases hx : Integral p x
  · exact hx
  · exact False.elim ((Cong.not_zero_one p) (h.symm.trans hp (gate_closed hp hx)))

theorem gate_equiv (hp : Prime p) (x y : Rat) :
    Cong p 1 (gate p x) (gate p y) ↔ (Integral p x ↔ Integral p y) := by
  constructor
  · intro h
    rw [← gate_detects hp x,← gate_detects hp y]
    exact ⟨fun t => h.symm.trans hp t,fun t => h.trans hp t⟩
  · intro h
    by_cases hx : Integral p x
    · exact (gate_open hp hx).trans hp (gate_open hp (h.mp hx)).symm
    · exact (gate_closed hp hx).trans hp (gate_closed hp (mt h.mpr hx)).symm

theorem code_difference (hp : Prime p) (hx : Integral p x) (hy : Integral p y) :
    (code p x - code p y) * ((1 + p*(x*x)) * (1 + p*(y*y))) =
    (x-y) * (1 + p*(-(x*y))) := by
  have hu : code p x * (1 + p*(x*x)) = x := by
    unfold code
    rw [Rat.mul_assoc,gate_id hp hx,Rat.mul_one]
  have hv : code p y * (1 + p*(y*y)) = y := by
    unfold code
    rw [Rat.mul_assoc,gate_id hp hy,Rat.mul_one]
  calc
    _ = code p x * (1 + p*(x*x)) * (1 + p*(y*y)) -
        code p y * (1 + p*(y*y)) * (1 + p*(x*x)) := by grind
    _ = _ := by rw [hu,hv]; grind

/-- The second coordinate preserves and reflects congruence to arbitrary depth
on integral arguments. -/
theorem code_isometry (hp : Prime p) (hx : Integral p x) (hy : Integral p y) (a : Nat) :
    Cong p a (code p x) (code p y) ↔ Cong p a x y := by
  have hd := code_difference hp hx hy
  let u : Rat := 1 + p*(x*x)
  let v : Rat := 1 + p*(y*y)
  let t : Rat := 1 + p*(-(x*y))
  change (code p x - code p y) * (u*v) = (x-y) * t at hd
  have hu : Integral p u := (Integral.one hp).add hp ((Integral.int hp p).mul hp (hx.mul hp hx))
  have hv : Integral p v := (Integral.one hp).add hp ((Integral.int hp p).mul hp (hy.mul hp hy))
  have ht : Integral p t := (Integral.one hp).add hp ((Integral.int hp p).mul hp (hx.mul hp hy).neg)
  constructor
  · rintro ⟨s,hs,he⟩
    have htn : t ≠ 0 := (hx.mul hp hy).neg.unit.1
    refine ⟨s * (u*v) * t⁻¹,(hs.mul hp (hu.mul hp hv)).mul hp (hx.mul hp hy).neg.unit.2,?_⟩
    calc
      _ = (x-y) * t * t⁻¹ := by rw [Rat.mul_assoc,Rat.mul_inv_cancel _ htn,Rat.mul_one]
      _ = _ := by rw [← hd,he]; grind
  · rintro ⟨s,hs,he⟩
    have hg : u*v * (gate p x * gate p y) = 1 := by
      have hu' : gate p x * u = 1 := gate_id hp hx
      have hv' : gate p y * v = 1 := gate_id hp hy
      calc
        _ = (gate p x * u)*(gate p y * v) := by grind
        _ = _ := by rw [hu',hv',Rat.mul_one]
    refine ⟨s * t * (gate p x * gate p y),
      (hs.mul hp ht).mul hp ((gate_integral hp hx).mul hp (gate_integral hp hy)),?_⟩
    calc
      _ = (code p x - code p y) * (u*v) * (gate p x * gate p y) := by
        rw [Rat.mul_assoc,hg,Rat.mul_one]
      _ = _ := by rw [hd,he]; grind

/-- The local ratio record of Lemma 7.2. The first coordinate is needed
only mod p, the second one mod p^a. -/
theorem recover_ratio (hp : Prime p) (a : Nat)
    (h₁ : Cong p 1 (gate p x) (gate p y))
    (h₂ : Cong p a (code p x) (code p y)) :
    (Integral p x ↔ Integral p y) ∧ (Integral p x → Cong p a x y) := by
  have h := (gate_equiv hp x y).mp h₁
  exact ⟨h,fun hx => (code_isometry hp hx (h.mp hx) a).mp h₂⟩



/-- Bézout with signs on both arguments, by the Euclidean algorithm. -/
theorem bezout (u v : Int) :
    ∃ i j : Int, u*i + v*j = (Int.gcd u v : Int) := by
  by_cases hv : v = 0
  · rw [hv,Int.gcd_zero_right]
    by_cases hu : 0 ≤ u
    · exact ⟨1,0,by omega⟩
    · exact ⟨-1,0,by omega⟩
  obtain ⟨i,j,he⟩ := bezout v (u%v)
  have h : Int.gcd v (u%v) = Int.gcd u v := by
    rw [← Int.gcd_add_mul_left_right v (u%v) (u/v),Int.emod_add_mul_ediv,Int.gcd_comm]
  rw [h] at he
  refine ⟨j,i-(u/v)*j, ?_⟩
  have := Int.emod_add_mul_ediv u v
  grind
termination_by v.natAbs
decreasing_by
  have := Int.emod_nonneg u hv
  have := Int.emod_lt u hv
  omega

theorem Prime.coprime (hp : Prime p) {d : Int} (hd : ¬p ∣ d) :
    Int.gcd d p = 1 := by
  rw [Int.gcd_eq_one_iff]
  intro c hc hcp
  obtain ⟨k,hk⟩ := hcp
  have hk' : p ∣ c*k := ⟨1,by grind⟩
  have hp' : p ≠ 0 := by have := hp.gt; omega
  rcases hp.split hk' with hpc | hpk
  · exact False.elim (hd (Int.dvd_trans hpc hc))
  · obtain ⟨t,ht⟩ := hpk
    exact ⟨t,Int.eq_of_mul_eq_mul_left hp' (by grind)⟩

theorem Integral.residue (hp : Prime p) (hx : Integral p x) :
    ∃ j : Nat, j ∈ List.range p.toNat ∧ Cong p 1 x (j : Rat) := by
  obtain ⟨n,d,hd,he⟩ := hx
  obtain ⟨i,j,hi⟩ := bezout d p
  rw [hp.coprime hd] at hi
  let r := (n*i)%p
  have h₀ : 0 ≤ r := Int.emod_nonneg _ (by have := hp.gt; omega)
  have h₁ : r < p := Int.emod_lt_of_pos _ (by have := hp.gt; omega)
  let k := (n*i)/p
  have hk : r + p*k = n*i := Int.emod_add_mul_ediv _ _
  let t := n*j + d*k
  have ht : n - r*d = p*t := by
    simp only [Int.natCast_one] at hi
    unfold t
    grind
  refine ⟨r.toNat,List.mem_range.mpr (by omega), (t : Rat)/(d : Rat),
    ⟨t,d,hd,Rat.div_mul_cancel (not_dvd_ne hd)⟩,?_⟩
  rw [Rat.pow_one, ← Rat.intCast_natCast,Int.toNat_of_nonneg h₀]
  apply cancel (not_dvd_ne hd)
  have he' := congrArg (fun a : Int => (a : Rat)) ht
  simp only [Rat.intCast_mul,Rat.intCast_sub] at he'
  have h' : (t : Rat)/(d : Rat)*(d : Rat) = (t : Rat) := Rat.div_mul_cancel (not_dvd_ne hd)
  grind

theorem Cong.int_dvd {i j : Int} (hp : Prime p) (h : Cong p 1 (i : Rat) (j : Rat)) :
    p ∣ i-j := by
  obtain ⟨t, ⟨n,d,hd,he⟩, h⟩ := h
  rw [Rat.pow_one] at h
  have hc : (i-j)*d = p*n := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_mul]
    grind
  exact (hp.split (show p ∣ (i-j)*d from ⟨n,hc⟩)).resolve_right hd


theorem Integral.nat (hp : Prime p) (i : Nat) : Integral p (i : Rat) := by
  rw [← Rat.intCast_natCast]
  exact int hp _

theorem Cong.unique_digit {i j : Nat} (hp : Prime p)
    (hi : i ∈ List.range p.toNat) (hj : j ∈ List.range p.toNat)
    (h : Cong p 1 (i : Rat) (j : Rat)) : i = j := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast j] at h
  have hd := h.int_dvd hp
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero] at hd
  rw [List.mem_range] at hi hj
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ (i : Int)) (by omega),
    Int.emod_eq_of_lt (by omega : 0 ≤ (j : Int)) (by omega)] at hd
  omega

def Unit (p : Int) (x : Rat) : Prop := ∃ t, Integral p t ∧ x*t = 1

theorem Unit.mul (hp : Prime p) (hx : Unit p x) (hy : Unit p y) : Unit p (x*y) := by
  obtain ⟨u,hu,hu'⟩ := hx
  obtain ⟨v,hv,hv'⟩ := hy
  exact ⟨u*v,hu.mul hp hv,by grind⟩

theorem Unit.of_not_cong (hp : Prime p) (h : ¬ Cong p 1 x y) : Unit p (x-y) := by
  have hne : x-y ≠ 0 := by
    intro he
    exact h ⟨0, Integral.zero hp, by grind⟩
  rcases integral_or_inverse hp ((x-y)⁻¹) with hi | ⟨t,ht,h'⟩
  · exact ⟨_,hi,Rat.mul_inv_cancel _ hne⟩
  · have he := congrArg (fun w => (x-y)*w) h'
    dsimp only at he
    rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ hne,Rat.one_mul,Rat.mul_one] at he
    exact False.elim (h ⟨t,ht,by rw [Rat.pow_one,he]⟩)

theorem Unit.shift (hp : Prime p) (hx : Unit p x) (hy : Integral p y) :
    Unit p (x+(p : Rat)*y) := by
  obtain ⟨t,ht,he⟩ := hx
  have h := (hy.mul hp ht).unit
  refine ⟨t * (1+(p : Rat)*(y*t))⁻¹, ht.mul hp h.2, ?_⟩
  rw [← Rat.mul_assoc, Rat.add_mul, he, Rat.mul_assoc, Rat.mul_inv_cancel _ h.1]

/-- A polynomial digit extractor. Iterating the divided falling factorial
gives triangular digits rather than the binomial representatives in the paper.
Both have degree p^j for digit j and recover a residue modulo p^a. -/
def roots (x : Rat) : List Nat → Rat
  | [] => 1
  | i :: is => (x - (i : Rat))*roots x is

theorem roots_perm (x : Rat) {as bs : List Nat} (h : as.Perm bs) : roots x as = roots x bs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [roots,ih]
  | swap => simp only [roots]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem roots_local (hp : Prime p) (hx : Integral p x) (as : List Nat) :
    Integral p (roots x as) := by
  induction as with
  | nil => exact Integral.one hp
  | cons i is ih => exact (hx.sub hp (Integral.nat hp i)).mul hp ih

theorem roots_delta (hp : Prime p) (hx : Integral p x) (hy : Integral p y) (as : List Nat) :
    ∃ t, Integral p t ∧ roots x as - roots y as = (x-y)*t := by
  induction as with
  | nil => exact ⟨0,Integral.zero hp,by simp only [roots]; grind⟩
  | cons i is ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨roots x is + (y - (i : Rat))*t,
      (roots_local hp hx _).add hp ((hy.sub hp (Integral.nat hp i)).mul hp ht),?_⟩
    simp only [roots]
    grind

theorem roots_unit (hp : Prime p) (as : List Nat) (h : ∀ i ∈ as, ¬ Cong p 1 x (i : Rat)) :
    Unit p (roots x as) := by
  induction as with
  | nil => exact ⟨1,Integral.one hp,Rat.one_mul _⟩
  | cons i is ih =>
    exact (Unit.of_not_cong hp (h i (by simp))).mul hp (ih (fun j hj => h j (by simp [hj])))

def step (p : Int) (x : Rat) : Rat := roots x (List.range p.toNat) / (p : Rat)

theorem step_local (hp : Prime p) (hx : Integral p x) : Integral p (step p x) := by
  obtain ⟨i,hi,t,ht,he⟩ := hx.residue hp
  rw [Rat.pow_one] at he
  have hs : step p x = t * roots x ((List.range p.toNat).erase i) := by
    apply cancel hp.nonzero
    unfold step
    rw [Rat.div_mul_cancel hp.nonzero,roots_perm x (List.perm_cons_erase hi),roots,he]
    grind
  rw [hs]
  exact ht.mul hp (roots_local hp hx _)


theorem step_slope (hp : Prime p) (hx : Integral p x) (hy : Integral p y)
    (h : Cong p 1 x y) :
    ∃ s, Integral p s ∧ Unit p s ∧
      (step p x - step p y)*(p : Rat) = (x-y)*s := by
  obtain ⟨i,hi,hyi⟩ := hy.residue hp
  have hxi := h.trans hp hyi
  let is := (List.range p.toNat).erase i
  have hu : Unit p (roots x is) := by
    apply roots_unit hp is
    intro j hj h'
    have he : i = j := Cong.unique_digit hp hi (List.mem_of_mem_erase hj)
      (hxi.symm.trans hp h')
    subst j
    exact List.nodup_range.not_mem_erase hj
  obtain ⟨v,hv,he⟩ := hyi
  rw [Rat.pow_one] at he
  obtain ⟨t,ht,hd⟩ := roots_delta hp hx hy is
  refine ⟨roots x is + p*(v*t),
    (roots_local hp hx _).add hp ((Integral.int hp p).mul hp (hv.mul hp ht)),
    hu.shift hp (hv.mul hp ht),?_⟩
  have hs (z : Rat) : step p z * (p : Rat) = (z-(i : Rat))*roots z is := by
    unfold step
    rw [Rat.div_mul_cancel hp.nonzero,roots_perm z (List.perm_cons_erase hi), roots]
  calc
    _ = step p x * p - step p y * p := by grind
    _ = _ := by rw [hs,hs]; grind

theorem step_cong (hp : Prime p) (hx : Integral p x) (hy : Integral p y)
    (h : Cong p 1 x y) (a : Nat) :
    Cong p a (step p x) (step p y) ↔ Cong p (a+1) x y := by
  obtain ⟨s,hs,⟨t,ht,he⟩,hd⟩ := step_slope hp hx hy h
  constructor
  · rintro ⟨u,hu,hu'⟩
    refine ⟨u*t,hu.mul hp ht,?_⟩
    calc
      _ = (x-y)*s*t := by rw [Rat.mul_assoc,he,Rat.mul_one]
      _ = _ := by rw [← hd,hu',Rat.pow_succ]; grind
  · rintro ⟨u,hu,hu'⟩
    refine ⟨u*s,hu.mul hp hs,?_⟩
    apply cancel hp.nonzero
    rw [hd,hu',Rat.pow_succ]
    grind

def digit (p : Int) (x : Rat) : Nat → Rat
  | 0 => x
  | i+1 => digit p (step p x) i

theorem digit_integral (hp : Prime p) (hx : Integral p x) (i : Nat) :
    Integral p (digit p x i) := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih => exact ih (step_local hp hx)

theorem Integral.pow (hp : Prime p) (hx : Integral p x) (i : Nat) :
    Integral p (x^i) := by
  induction i with
  | zero => rw [Rat.pow_zero]; exact Integral.one hp
  | succ i ih => rw [Rat.pow_succ]; exact ih.mul hp hx

/-- Equivalence between a list of a prime-field residues and one residue
modulo the prime power. No restriction on the sign of either rational. -/
theorem digit_iff (hp : Prime p) (hx : Integral p x) (hy : Integral p y) (a : Nat) :
    (∀ i < a, Cong p 1 (digit p x i) (digit p y i)) ↔ Cong p a x y := by
  induction a generalizing x y with
  | zero =>
    exact ⟨fun _ => ⟨x-y,hx.sub hp hy,by rw [Rat.pow_zero,Rat.one_mul]⟩,fun _ _ h => by omega⟩
  | succ a ih =>
    constructor
    · intro h
      have he : Cong p 1 x y := h 0 (by omega)
      apply (step_cong hp hx hy he a).mp
      apply (ih (step_local hp hx) (step_local hp hy)).mp
      exact fun i hi => h (i+1) (by omega)
    · intro h
      have he : Cong p 1 x y := by
        obtain ⟨t,ht,he⟩ := h
        exact ⟨(p : Rat)^a*t, ((Integral.int hp p).pow hp a).mul hp ht,
          by rw [he,Rat.pow_succ,Rat.pow_one]; grind⟩
      intro i hi
      cases i with
      | zero => exact he
      | succ i =>
        exact (ih (step_local hp hx) (step_local hp hy)).mpr
          ((step_cong hp hx hy he a).mpr h) i (by omega)

theorem recover_ratio_digits (hp : Prime p) (a : Nat)
    (h₁ : Cong p 1 (gate p x) (gate p y))
    (h₂ : ∀ i < a, Cong p 1 (digit p (code p x) i) (digit p (code p y) i)) :
    (Integral p x ↔ Integral p y) ∧ (Integral p x → Cong p a x y) :=
  recover_ratio hp a h₁ ((digit_iff hp (maps_integral hp x).2 (maps_integral hp y).2 a).mp h₂)


section Pivots
variable {ρ κ : Type}

def linear (u v : κ → Rat) : List κ → Rat
  | [] => 0
  | j :: js => u j * v j + linear u v js

theorem linear_integral (hp : Prime p) (c v : κ → Rat) (js : List κ)
    (hc : ∀ j, Integral p (c j)) (hv : ∀ j, Integral p (v j)) :
    Integral p (linear c v js) := by
  induction js with
  | nil => exact Integral.zero hp
  | cons i is ih => exact ((hc i).mul hp (hv i)).add hp ih

theorem linear_cong (hp : Prime p) (c d v : κ → Rat) (js : List κ)
    (hc : ∀ j, Cong p a (c j) (d j)) (hv : ∀ j, Integral p (v j)) :
    Cong p a (linear c v js) (linear d v js) := by
  induction js with
  | nil => exact Cong.refl hp _ _
  | cons i is ih =>
    obtain ⟨t,ht,he⟩ := (hc i).scale hp (hv i)
    obtain ⟨u,hu,hu'⟩ := ih
    exact ⟨t+u,ht.add hp hu,by simp only [linear]; grind⟩

/-- A pivot description of a rational image. The two properties are
the linear algebra inputs. This formulation does not assume that a
particular choice of pivots has already minimised a valuation. -/
structure Pivots (V : (ρ → Rat) → Prop) (J : List κ)
    (row : κ → ρ) (c : ρ → κ → Rat) : Prop where
  rows : ∀ y, V y → ∀ i, y i = linear (c i) (fun j => y (row j)) J
  free : ∀ v : κ → Rat, ∃ y, V y ∧ ∀ j, y (row j) = v j

/-- A vector of representatives belongs to the reduced image if there
is an integral-at-p preimage in the given rational subspace. -/
def InModule (p : Int) (a : Nat) (V : (ρ → Rat) → Prop) (r : ρ → Rat) : Prop :=
  ∃ y, V y ∧ (∀ i, Integral p (y i)) ∧ ∀ i, Cong p a (y i) (r i)

theorem module_transport (hp : Prime p) {V W : (ρ → Rat) → Prop} {J : List κ}
    {row : κ → ρ} {c d : ρ → κ → Rat}
    (hV : Pivots V J row c) (hW : Pivots W J row d)
    (hd : ∀ i j, Integral p (d i j)) (h : ∀ i j, Cong p a (c i j) (d i j))
    {r : ρ → Rat} (hr : InModule p a V r) : InModule p a W r := by
  obtain ⟨y,hy,hi,hc⟩ := hr
  obtain ⟨z,hz,he⟩ := hW.free (fun j => y (row j))
  have he' : (fun j => z (row j)) = (fun j => y (row j)) := funext he
  refine ⟨z,hz,?_,?_⟩
  · intro i
    rw [hW.rows z hz i, he']
    exact linear_integral hp _ _ _ (hd i) (fun j => hi (row j))
  · intro i
    apply Cong.trans hp _ (hc i)
    rw [hW.rows z hz i,hV.rows y hy i,he']
    exact (linear_cong hp _ _ _ _ (h i) (fun j => hi (row j))).symm

/-- Once the pivot data are available, equal lists of prime-field residues
determine exactly the same reduced modules on an arbitrary observed row set. -/
theorem module_of_digits (hp : Prime p) {V W : (ρ → Rat) → Prop} {J : List κ}
    {row : κ → ρ} {c d : ρ → κ → Rat}
    (hV : Pivots V J row c) (hW : Pivots W J row d)
    (hc : ∀ i j, Integral p (c i j))
    (hg : ∀ i j, Cong p 1 (gate p (c i j)) (gate p (d i j)))
    (hz : ∀ i j l, l < a →
      Cong p 1 (digit p (code p (c i j)) l) (digit p (code p (d i j)) l)) (r : ρ → Rat) :
    InModule p a V r ↔ InModule p a W r := by
  have h := fun i j => recover_ratio_digits hp a (hg i j) (hz i j)
  have hd := fun i j => (h i j).1.mp (hc i j)
  have he := fun i j => (h i j).2 (hc i j)
  exact ⟨module_transport hp hV hW hd he,
    module_transport hp hW hV hc (fun i j => (he i j).symm)⟩

end Pivots
end TensorLimits.LocalRatios

