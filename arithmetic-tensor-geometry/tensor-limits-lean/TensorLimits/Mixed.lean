import TensorLimits.Signatures

/-! # Binary words over varying characteristics (§6.2)

Substitution expands integral polynomials literally and tests every
coefficient. No fixed characteristic or VC dimension is assumed.
-/

namespace TensorLimits.Mixed
open TensorLimits.Signatures
open scoped Classical

variable {I A X : Type} {is : List I} {d L v B C : Nat}

abbrev Row (I : Type) := (I → Nat) × Int
abbrev Raw (I : Type) := List (Row I)

def mass : Raw I → Nat
  | [] => 0
  | p::t => p.2.natAbs + mass t

def Poly (is : List I) (d L : Nat) (P : Raw I) : Prop :=
  mass P ≤ L ∧ ∀ p ∈ P, total p.1 is ≤ d

noncomputable def coeff (P : Raw I) (e : I → Nat) : Int :=
  (P.map fun p => if p.1 = e then p.2 else 0).sum

def neg (P : Raw I) : Raw I := P.map fun p => (p.1,-p.2)

def times (p : Row I) (P : Raw I) : Raw I :=
  P.map fun q => ((fun i => p.1 i + q.1 i),p.2 * q.2)

def mul (P Q : Raw I) := P.flatMap fun p => times p Q

def one (I : Type) : Raw I := [(fun _ => 0,1)]

theorem total_add (is : List I) (e f : I → Nat) :
    total (fun i => e i + f i) is = total e is + total f is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [total,ih]; omega

theorem coeff_add (P Q : Raw I) (e : I → Nat) :
    coeff (P++Q) e = coeff P e + coeff Q e := by
  induction P with
  | nil => simp [coeff]
  | cons p t ih => unfold coeff at *; simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Int.add_assoc]

theorem coeff_neg (P : Raw I) (e : I → Nat) :
    coeff (neg P) e = -coeff P e := by
  induction P with
  | nil => simp [coeff,neg]
  | cons p t ih =>
    unfold coeff neg at *
    simp only [List.map_cons,List.sum_cons,ih]
    split <;> omega

theorem mass_add (P Q : Raw I) : mass (P++Q) = mass P + mass Q := by
  induction P with
  | nil => simp [mass]
  | cons p P ih => simp [mass,ih,Nat.add_assoc]

theorem mass_neg (P : Raw I) : mass (neg P) = mass P := by
  induction P with
  | nil => rfl
  | cons p P ih => unfold neg at *; simp [mass,ih]

theorem mass_mul (P Q : Raw I) : mass (mul P Q) = mass P * mass Q := by
  have h (p : Row I) (R : Raw I) : mass (times p R) = p.2.natAbs * mass R := by
    induction R with
    | nil => simp [times,mass]
    | cons q R ih =>
      unfold times at *
      simp [mass,ih,Int.natAbs_mul,Nat.mul_add]
  induction P with
  | nil => simp [mul,mass]
  | cons p P ih =>
    unfold mul at *
    rw [List.flatMap_cons,mass_add,h,ih,mass,Nat.add_mul]

theorem coeff_mass (P : Raw I) (e : I → Nat) : (coeff P e).natAbs ≤ mass P := by
  induction P with
  | nil => simp [coeff,mass]
  | cons p t ih =>
    unfold coeff at *
    rw [List.map_cons,List.sum_cons,mass]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add _ ih
    split <;> simp

variable {g h : Raw I}

theorem Poly.unit (is : List I) (d : Nat) : Poly is d 1 (one I) := by
  refine ⟨by exact Nat.le_refl 1,?_⟩
  intro p hp
  simp [one] at hp
  subst p
  induction is with
  | nil => simp [total]
  | cons i is ih => simpa [total] using ih

theorem Poly.add (p : Poly is d B g) (q : Poly is d C h) : Poly is d (B+C) (g++h) := by
  refine ⟨by rw [mass_add]; exact Nat.add_le_add p.1 q.1,?_⟩
  intro t ht
  exact (List.mem_append.mp ht).elim (p.2 t) (q.2 t)

theorem Poly.negative (p : Poly is d B g) : Poly is d B (neg g) := by
  refine ⟨by rw [mass_neg];exact p.1,?_⟩
  intro t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  exact p.2 q hq

theorem Poly.product {t : Nat} (p : Poly is d B g) (q : Poly is t C h) :
    Poly is (d+t) (B*C) (mul g h) := by
  refine ⟨by rw [mass_mul]; exact Nat.mul_le_mul p.1 q.1,?_⟩
  intro r hr
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,hb1,rfl⟩ := List.mem_map.mp hb
  change total (fun i => a.1 i + b.1 i) is ≤ d+t
  rw [total_add]
  exact Nat.add_le_add (p.2 a ha) (q.2 b hb1)

inductive Test (A : Type) where
  | zero
  | unit
  | var (a : A)
  | add (a b : Test A)
  | sub (a b : Test A)
  | mul (a b : Test A)

def Test.eval (u : A → Int) : Test A → Int
  | .zero => 0
  | .unit => 1
  | .var a => u a
  | .add a b => a.eval u + b.eval u
  | .sub a b => a.eval u - b.eval u
  | .mul a b => a.eval u * b.eval u

def Test.expand (P : A → Raw I) : Test A → Raw I
  | .zero => []
  | .unit => one I
  | .var a => P a
  | .add a b => a.expand P ++ b.expand P
  | .sub a b => a.expand P ++ neg (b.expand P)
  | .mul a b => Mixed.mul (a.expand P) (b.expand P)

def bits (f : A → X → Bool) (x : X) (a : A) : Int := if f a x then 1 else 0

def Admissible (P : A → Raw I) (f : A → X → Bool) (s : List X) : Prop :=
  ∀ x ∈ s, ∃ p : Int, 1 < p ∧ ∀ t : Test A,
    (∀ e, coeff (t.expand P) e = 0) → p ∣ t.eval (bits f x)

variable {P : A → Raw I} {f : A → X → Bool} {s : List X}
  {cs : List A} {u w : X → Int}

def Rep (P : A → Raw I) (f : A → X → Bool) (s : List X)
    (is : List I) (d B : Nat) (u : X → Int) : Prop :=
  ∃ t : Test A, Poly is d B (t.expand P) ∧ ∀ x ∈ s, t.eval (bits f x) = u x

theorem Rep.plus (hu : Rep P f s is d B u) (hw : Rep P f s is d C w) :
    Rep P f s is d (B+C) (fun x => u x + w x) := by
  obtain ⟨a,ha,h⟩ := hu
  obtain ⟨b,hb,k⟩ := hw
  exact ⟨.add a b,ha.add hb,fun x hx => by simp [Test.eval,h x hx,k x hx]⟩

theorem Rep.minus (hu : Rep P f s is d B u) (hw : Rep P f s is d C w) :
    Rep P f s is d (B+C) (fun x => u x - w x) := by
  obtain ⟨a,ha,h⟩ := hu
  obtain ⟨b,hb,k⟩ := hw
  exact ⟨.sub a b,ha.add hb.negative,fun x hx => by simp [Test.eval,h x hx,k x hx]⟩

theorem Rep.change {d' : Nat} (hu : Rep P f s is d B u) (hd : d ≤ d')
    (h : B ≤ C) (he : ∀ x ∈ s, u x = w x) : Rep P f s is d' C w := by
  obtain ⟨a,ha,h'⟩ := hu
  exact ⟨a,⟨Nat.le_trans ha.1 h,fun _ hx => Nat.le_trans (ha.2 _ hx) hd⟩,
    fun x hx => (h' x hx).trans (he x hx)⟩

theorem Rep.zero : Rep P f s is d 0 (fun _ => 0) :=
  ⟨.zero,⟨Nat.le_refl _,by simp [Test.expand]⟩,fun _ _ => rfl⟩

theorem mon_rep (hp : ∀ a, Poly is d L (P a)) (cs : List A) :
    Rep P f s is (d*cs.length) (L^cs.length) (mon f cs) := by
  induction cs with
  | nil =>
    rw [List.length_nil,Nat.pow_zero]
    exact ⟨.unit,.unit is _,fun _ _ => rfl⟩
  | cons a cs ih =>
    obtain ⟨t,ht,he⟩ := ih
    rw [List.length_cons,Nat.mul_succ,Nat.pow_succ,Nat.add_comm,Nat.mul_comm _ L]
    refine ⟨.mul (.var a) t,(hp a).product ht,?_⟩
    intro x hx
    simp only [Test.eval,he x hx,mon_cons,bits]

/-- Forward expansion of a pattern indicator. -/
theorem encode (cs : List A) (bs : List Bool) (hl : bs.length = cs.length)
    (u : X → Int) (h : ∀ t : List A, t.length ≤ cs.length →
      Rep P f s is d B (fun x => u x * mon f t x)) :
    Rep P f s is d (2^cs.length * B) (fun x => u x * point f cs bs x) := by
  induction cs generalizing bs u with
  | nil =>
    cases bs with
    | nil => simpa [mon,point,word] using h [] (Nat.le_refl _)
    | cons => simp at hl
  | cons a cs ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      let w := fun x => u x * (if f a x then 1 else 0)
      have hw : ∀ t : List A, t.length ≤ cs.length →
          Rep P f s is d B (fun x => w x * mon f t x) := by
        intro t ht
        simpa only [w,Int.mul_assoc,mon_cons] using h (a::t) (by simp [ht])
      have top := ih bs hl w hw
      rw [List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
      cases b with
      | true =>
        exact top.change (Nat.le_refl _) (Nat.le_add_right _ _)
          (fun x _ => by simp only [point_true,w,Int.mul_assoc])
      | false =>
        have low := ih bs hl u (fun t ht => h t (by simp;omega))
        exact (low.minus top).change (Nat.le_refl _) (Nat.le_refl _)
          (fun x _ => by simp only [point_false,w,Int.mul_assoc,Int.mul_sub])

/-- Reverse expansion. If a pattern vanishes, the leading monomial
can be expressed using lower degrees with an explicit norm bound. -/
theorem decode (cs : List A) (bs : List Bool) (hl : bs.length = cs.length)
    (u : X → Int) (h : ∀ t : List A, t.length < cs.length →
      Rep P f s is d B (fun x => u x * mon f t x))
    (hpoint : Rep P f s is d C (fun x => u x * point f cs bs x)) :
    Rep P f s is d (C + 2^cs.length * B) (fun x => u x * mon f cs x) := by
  induction cs generalizing C bs u with
  | nil =>
    cases bs with
    | nil =>
      exact hpoint.change (Nat.le_refl _) (Nat.le_add_right _ _)
        (fun x _ => by simp [mon,point,word])
    | cons => simp at hl
  | cons a cs ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      let w := fun x => u x * (if f a x then 1 else 0)
      have hw : ∀ t : List A, t.length < cs.length →
          Rep P f s is d B (fun x => w x * mon f t x) := by
        intro t ht
        simpa only [w,Int.mul_assoc,mon_cons] using h (a::t) (by simp [ht])
      have ht : Rep P f s is d (2^cs.length * B + C) (fun x => w x * point f cs bs x) := by
        cases b with
        | true =>
          exact hpoint.change (Nat.le_refl _) (Nat.le_add_left _ _)
            (fun x _ => by simp [point_true,w,Int.mul_assoc])
        | false =>
          have low := encode cs bs hl u (fun t ht => h t (by simp;omega))
          exact (low.minus hpoint).change (Nat.le_refl _) (Nat.le_refl _)
            (fun x _ => by simp only [point_false,Int.mul_sub,w,Int.mul_assoc];omega)
      rw [List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
      exact (ih bs hl w hw ht).change (Nat.le_refl _) (by omega)
        (fun x _ => by simp only [mon_cons,w,Int.mul_assoc])

theorem missing (f : A → X → Bool) (s : List X) (hv : s.length < 2^v)
    (cs : List A) (hc : v < cs.length) :
    ∃ bs : List Bool, bs.length = cs.length ∧ ∀ x ∈ s, word f cs x ≠ bs := by
  apply Classical.byContradiction
  intro hn
  have hh : ∀ b ∈ binary cs.length, b ∈ s.map (word f cs) := by
    intro b hb
    apply Classical.byContradiction
    intro h
    exact hn ⟨b,binary_entries _ _ hb,
      fun x hx he => h (List.mem_map.mpr ⟨x,hx,he⟩)⟩
  have hle := length_mono (binary_nodup _) hh
  rw [binary_length,List.length_map] at hle
  have hpow : 2^v ≤ 2^cs.length := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hc)
  omega

theorem reduce (hL : 1 ≤ L) (hp : ∀ a, Poly is d L (P a)) (hv : s.length < 2^v)
    (m n : Nat) (hm : n ≤ m) (cs : List A) (hc : cs.length ≤ n) :
    Rep P f s is (d*v) (2^(m*n) * L^v) (mon f cs) := by
  induction n generalizing cs with
  | zero =>
    have hh : cs.length ≤ v := by omega
    exact (mon_rep (s := s) (f := f) hp cs).change (Nat.mul_le_mul_left d hh)
      (by simpa using Nat.pow_le_pow_right hL hh) (fun _ _ => rfl)
  | succ n ih =>
    by_cases hh : cs.length ≤ v
    · exact (mon_rep (s := s) (f := f) hp cs).change (Nat.mul_le_mul_left d hh)
        (Nat.le_trans (Nat.pow_le_pow_right hL hh)
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))) (fun _ _ => rfl)
    obtain ⟨bs,hbs,hmiss⟩ := missing f s hv cs (by omega)
    have low (t : List A) (ht : t.length < cs.length) :
        Rep P f s is (d*v) (2^(m*n) * L^v) (fun x => 1 * mon f t x) := by
      simpa only [Int.one_mul] using ih (by omega) t (by omega)
    have absent : Rep P f s is (d*v) 0 (fun x => (1:Int) * point f cs bs x) :=
      Rep.zero.change (Nat.le_refl _) (Nat.le_refl _) (fun x hx => by simp [point,hmiss x hx])
    have hr := decode cs bs hbs (fun _ => 1) low absent
    exact hr.change (Nat.le_refl _) (by
      rw [Nat.zero_add,← Nat.mul_assoc,← Nat.pow_add,Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
      (fun _ _ => by simp)

theorem indicator (hL : 1 ≤ L) (hp : ∀ a, Poly is d L (P a)) (hv : s.length < 2^v)
    (cs : List A) (x : X) :
    Rep P f s is (d*v) (2^(cs.length*(cs.length+1)) * L^v)
      (point f cs (word f cs x)) := by
  have low (t : List A) (ht : t.length ≤ cs.length) :
      Rep P f s is (d*v) (2^(cs.length*cs.length) * L^v) (fun x => 1 * mon f t x) := by
    simpa only [Int.one_mul] using reduce (f := f) hL hp hv cs.length cs.length (Nat.le_refl _) t ht
  have hr := encode cs (word f cs x) (by simp [word]) (fun _ => 1) low
  exact hr.change (Nat.le_refl _) (by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.mul_succ,Nat.add_comm];exact Nat.le_refl _) (fun _ _ => by simp)

/-- Terms of a polynomial of total degree d vanish outside its simplex. -/
theorem outside (hi : ∀ i, i ∈ is) (hg : Poly is d B g)
    {e : I → Nat} (he : e ∉ simplex is d) : coeff g e = 0 := by
  have hz : ∀ p ∈ g, p.1 ≠ e := by
    intro p hp h
    apply he
    exact simplex_mem is d e (h ▸ hg.2 _ hp) (fun i hni => False.elim (hni (hi i)))
  clear hg
  induction g with
  | nil => rfl
  | cons p g ih =>
    have hh := ih (fun q hq => hz q (List.mem_cons_of_mem _ hq))
    unfold coeff at *
    rw [List.map_cons,List.sum_cons,if_neg (hz p (by simp)),hh,Int.zero_add]

noncomputable def row (P : A → Raw I) (t : Test A) := coeff (t.expand P)

theorem row_add (P : A → Raw I) (a b : Test A) (e : I → Nat) :
    row P (.add a b) e = row P a e + row P b e := coeff_add _ _ _

theorem row_sub (P : A → Raw I) (a b : Test A) (e : I → Nat) :
    row P (.sub a b) e = row P a e - row P b e := by
  simp only [row,Test.expand,coeff_add,coeff_neg,Int.sub_eq_add_neg]

/-- Linear combinations of tests vanishing on a sample still vanish on
that sample. The coefficient bound is needed only on the generators. -/
theorem transport {T : X → Test A} {t : List X} {x : X} {b : (I → Nat) → Int}
    (hi : ∀ i, i ∈ is) (hT : ∀ y, Poly is d B ((T y).expand P))
    (hzero : ∀ y ∈ t, (T y).eval (bits f x) = 0)
    (hb : IntegralSpan (t.map (fun y => row P (T y))) b) :
    ∃ a : Test A, row P a = b ∧ a.eval (bits f x) = 0 ∧
      ∀ e ∉ simplex is d, b e = 0 := by
  induction hb with
  | zero => exact ⟨.zero,by funext e; rfl,rfl,fun _ _ => rfl⟩
  | basis h =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact ⟨T y,rfl,hzero y hy,fun _ he => outside hi (hT _) he⟩
  | add _ _ i j =>
    obtain ⟨a,rfl,ha,ha'⟩ := i
    obtain ⟨b,rfl,hb,hb'⟩ := j
    exact ⟨.add a b,funext (row_add _ _ _), by simp [Test.eval,ha,hb],
      fun e he => by simp [ha' e he,hb' e he]⟩
  | sub _ _ i j =>
    obtain ⟨a,rfl,ha,ha'⟩ := i
    obtain ⟨b,rfl,hb,hb'⟩ := j
    exact ⟨.sub a b,funext (row_sub _ _ _), by simp [Test.eval,ha,hb],
      fun e he => by simp [ha' e he,hb' e he]⟩

theorem strict_indicators (hi : ∀ i, i ∈ is)
    (h : Admissible P f s) (hd : (s.map (word f cs)).Nodup)
    (T : X → Test A) (hT : ∀ y, Poly is d B ((T y).expand P))
    (hh : ∀ y, ∀ x ∈ s, (T y).eval (bits f x) = point f cs (word f cs y) x) :
    Strict (simplex is d) (s.map (fun y => row P (T y))) := by
  have hinj := (nodup_inj hd).2
  suffices ∀ t : List X, t.Nodup → (∀ y ∈ t, y ∈ s) →
      Strict (simplex is d) (t.map (fun y => row P (T y))) from
    this s (nodup_inj hd).1 (fun _ hy => hy)
  intro t
  induction t with
  | nil => exact fun _ _ => True.intro
  | cons x t ih =>
    intro ht hs
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp ht
    have hxs := hs x (by simp)
    have hts (y) (hy : y ∈ t) := hs y (List.mem_cons_of_mem _ hy)
    refine ⟨?_,ih ht hts⟩
    intro b hb he
    have hzero (y) (hy : y ∈ t) : (T y).eval (bits f x) = 0 := by
      have hne : word f cs x ≠ word f cs y := fun hy' =>
        hx ((hinj x hxs y (hts y hy) hy').symm ▸ hy)
      simp [hh y x hxs,point,hne]
    obtain ⟨a,rfl,ha,ha'⟩ := transport hi hT hzero hb
    obtain ⟨p,hp,hp'⟩ := h x hxs
    have hv := hp' (.sub (T x) a) (by
      intro e
      change row P (.sub (T x) a) e = 0
      rw [row_sub]
      by_cases hm : e ∈ simplex is d
      · exact Int.sub_eq_zero.mpr (he e hm)
      · have hhx : row P (T x) e = 0 := outside hi (hT x) hm
        rw [hhx,ha' e hm,Int.sub_self])
    have h1 : p ∣ (1:Int) := by simpa [Test.eval,hh x x hxs,ha,point] using hv
    have h2 := Int.dvd_iff_emod_eq_zero.mp h1
    rw [Int.emod_eq_of_lt (by decide) hp] at h2
    contradiction

/-- Finite mixed-characteristic estimate. Here m = cs.length, a =
is.length, and simplexCard a (d*v) is the binomial coefficient
(a+d*v choose a). Taking v one above the binary logarithm of the sample
avoids a separate VC dimension estimate. -/
theorem mixed_bound (hi : ∀ i, i ∈ is) (hL : 1 ≤ L)
    (hp : ∀ a, Poly is d L (P a)) (h : Admissible P f s)
    (hd : (s.map (word f cs)).Nodup) (hv : s.length < 2^v) :
    2^s.length ≤ (2 * (s.length * (2^(cs.length*(cs.length+1)) * L^v)) + 1)^
      simplexCard is.length (d*v) := by
  let B := 2^(cs.length*(cs.length+1)) * L^v
  let T : X → Test A := fun x => (indicator (f := f) hL hp hv cs x).choose
  have hT (y : X) : Poly is (d*v) B ((T y).expand P) :=
    (indicator (f := f) hL hp hv cs y).choose_spec.1
  have hval (y : X) := (indicator (f := f) hL hp hv cs y).choose_spec.2
  have strict := strict_indicators hi h hd T hT hval
  have bound : ∀ b ∈ s.map (fun y => row P (T y)),
      ∀ e ∈ simplex is (d*v), (b e).natAbs ≤ B := by
    intro b hb e _
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact Nat.le_trans (coeff_mass ((T y).expand P) e) (hT y).1
  have hc := strict_count _ strict B bound
  rw [List.length_map,simplex_length] at hc
  exact hc

end TensorLimits.Mixed
