import Std

/-!
# Integer relations and binary signatures

A direct argument for the interpolation and rank-counting steps in
Sections 6, 9, 10 and 11. All products and linear tests are integral.
The common modulus can be composite. We normalize the annihilator
of the integer rows before taking residues.
-/

namespace TensorLimits.Signatures

variable {X A : Type}

/-- Integer-linear functional depending only on the specified finite sample. -/
structure Probe (s : List X) where
  eval : (X → Int) → Int
  add : ∀ a b, eval (fun x => a x + b x) = eval a + eval b
  smul : ∀ (t : Int) a, eval (fun x => t * a x) = t * eval a
  agree : ∀ {a b}, (∀ x ∈ s, a x = b x) → eval a = eval b

variable {s : List X}

theorem Probe.zero (L : Probe s) : L.eval (fun _ => 0) = 0 := by
  simpa using L.smul 0 (fun _ => 0)

theorem Probe.sub (L : Probe s) (a b : X → Int) :
    L.eval (fun x => a x - b x) = L.eval a - L.eval b := by
  have h : L.eval (fun x => a x + -1 * b x) = L.eval a + -1 * L.eval b := by
    rw [L.add a (fun x => -1 * b x), L.smul (-1) b]
  simpa [Int.sub_eq_add_neg] using h

def Probe.extend {t : List X} (L : Probe t) (ht : ∀ x ∈ t, x ∈ s) : Probe s where
  eval := L.eval
  add := L.add
  smul := L.smul
  agree h := L.agree (fun x hx => h x (ht x hx))

/-- Eliminate one coordinate from the dependence problem. -/
def eliminate (p : X) (v a : X → Int) := fun x => v p * a x - a p * v x

def Probe.pivot (L : Probe s) {p : X} (hp : p ∈ s) (v : X → Int) : Probe s where
  eval a := L.eval (eliminate p v a)
  add a b := by
    have h : eliminate p v (fun x => a x + b x) =
        (fun x => eliminate p v a x + eliminate p v b x) := by
      funext x
      simp only [eliminate, Int.mul_add, Int.add_mul]
      omega
    rw [h, L.add]
  smul t a := by
    have h : eliminate p v (fun x => t * a x) = (fun x => t * eliminate p v a x) := by
      funext x
      simp only [eliminate, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm (v p) t]
    rw [h, L.smul]
  agree h := L.agree (by
    intro x hx
    simp only [eliminate, h x hx, h p hp])

/-- Any rectangular matrix with more sample entries than rows has
a nonzero integer dependence. A row with a nonzero entry is removed
together with the pivot, avoiding fractions. -/
theorem relation (g : List (X → Int)) {s : List X} (hs : s.Nodup)
    (h : g.length < s.length) :
    ∃ L : Probe s, (∀ a ∈ g, L.eval a = 0) ∧ ∃ u, L.eval u ≠ 0 := by
  classical
  generalize hng : g.length = n at h
  induction n generalizing g s with
  | zero =>
    cases g with
    | cons => simp at hng
    | nil =>
      have hx : s ≠ [] := by intro hx; simp [hx] at h
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s hx
      let L : Probe s := ⟨fun a => a x, fun _ _ => rfl, fun _ _ => rfl, fun h => h x hx⟩
      exact ⟨L, by simp, fun _ => 1, by show (1:Int) ≠ 0; decide⟩
  | succ n ih =>
    cases g with
    | nil => simp at hng
    | cons v g =>
    simp only [List.length_cons, Nat.succ.injEq] at hng
    subst n
    by_cases hp : ∃ p ∈ s, v p ≠ 0
    · obtain ⟨p,hp,hv⟩ := hp
      have hlen : (g.map (eliminate p v)).length < (s.erase p).length := by
        rw [List.length_map, List.length_erase_of_mem hp]; omega
      obtain ⟨L,hL,u,hu⟩ := ih (g.map (eliminate p v)) (hs.erase p)
        (List.length_map _) (by simpa using hlen)
      let E : Probe s := L.extend (fun _ he => List.mem_of_mem_erase he)
      refine ⟨E.pivot hp v, ?_, (fun x => if x = p then 0 else u x), ?_⟩
      · intro a ha
        change L.eval (eliminate p v a) = 0
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (L.agree (a := eliminate p a a) (b := fun _ => 0) (by simp [eliminate])).trans L.zero
        · exact hL _ (List.mem_map_of_mem ha)
      · change L.eval (eliminate p v (fun x => if x = p then 0 else u x)) ≠ 0
        rw [L.agree (b := fun x => v p * u x) (by
          intro x hx
          have hne : x ≠ p := fun hEq => hs.not_mem_erase (hEq ▸ hx)
          simp [eliminate, hne]), L.smul]
        exact fun hEq => (Int.mul_eq_zero.mp hEq).elim hv hu
    · obtain ⟨L,hL,u,hu⟩ := ih g hs rfl (by omega)
      refine ⟨L, ?_, u, hu⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (L.agree (a := a) (b := fun _ => 0) (fun x hx => Classical.byContradiction (fun hh => hp ⟨x,hx,hh⟩))).trans L.zero
      · exact hL a ha


/-- Divide through a common factor in the image of a probe. -/
def Probe.divide (L : Probe s) {p : Int} (hp : 1 < p)
    (hd : ∀ u, p ∣ L.eval u) : Probe s where
  eval u := L.eval u / p
  add a b := by
    apply Int.eq_of_mul_eq_mul_left (a := p) (by omega)
    rw [Int.mul_ediv_cancel' (hd _), Int.mul_add, Int.mul_ediv_cancel' (hd _),
        Int.mul_ediv_cancel' (hd _), L.add]
  smul t a := by
    apply Int.eq_of_mul_eq_mul_left (a := p) (by omega)
    rw [Int.mul_ediv_cancel' (hd _), Int.mul_left_comm, Int.mul_ediv_cancel' (hd _), L.smul]
  agree h := by rw [L.agree h]

theorem Probe.primitive {g : List (X → Int)} {p : Int} (hp : 1 < p)
    (L : Probe s) (hL : ∀ a ∈ g, L.eval a = 0) (u : X → Int) (hu : L.eval u ≠ 0) :
    ∃ K : Probe s, (∀ a ∈ g, K.eval a = 0) ∧ ∃ z, ¬ p ∣ K.eval z := by
  by_cases h : ∀ a, p ∣ L.eval a
  · let D := L.divide hp h
    have hd : p * D.eval u = L.eval u := Int.mul_ediv_cancel' (h _)
    have hn : D.eval u ≠ 0 := by
      intro hzero
      rw [hzero, Int.mul_zero] at hd
      exact hu hd.symm
    have hlt : (D.eval u).natAbs < (L.eval u).natAbs := by
      have hp' : 2 ≤ p.natAbs := by omega
      have hh := Nat.mul_le_mul_right (D.eval u).natAbs hp'
      have hu' := Int.natAbs_pos.mpr hn
      rw [← hd, Int.natAbs_mul]
      omega
    exact Probe.primitive hp D (fun a ha => by
      change L.eval a / p = 0
      simp [hL a ha]) u hn
  · obtain ⟨a,ha⟩ := Classical.not_forall.mp h
    -- The distinguished witness may change after normalisation.
    exact ⟨L,hL,a,ha⟩
termination_by (L.eval u).natAbs

/-- Rational span in integral coordinates, via clearing denominators. -/
inductive Span (g : List (X → Int)) : (X → Int) → Prop where
  | basis {a} (h : a ∈ g) : Span g a
  | zero : Span g (fun _ => 0)
  | add {a b} : Span g a → Span g b → Span g (fun x => a x + b x)
  | smul (t : Int) {a} : Span g a → Span g (fun x => t * a x)
  | clear {t : Int} {a} (h : t ≠ 0) : Span g (fun x => t * a x) → Span g a

theorem Span.vanish {g : List (X → Int)} {a : X → Int} (ha : Span g a)
    (L : Probe s) (hL : ∀ b ∈ g, L.eval b = 0) : L.eval a = 0 := by
  induction ha with
  | basis h => exact hL _ h
  | zero => exact L.zero
  | add _ _ ih jk => rw [L.add, ih, jk]; rfl
  | smul t _ ih => rw [L.smul, ih, Int.mul_zero]
  | clear h _ ih => rw [L.smul] at ih; exact (Int.mul_eq_zero.mp ih).resolve_left h

theorem Probe.mod_eq (L : Probe s) {a b : X → Int} {p : Int}
    (h : ∀ x ∈ s, p ∣ a x - b x) : p ∣ L.eval a - L.eval b := by
  rw [← L.sub]
  refine ⟨L.eval (fun x => (a x - b x) / p), ?_⟩
  rw [← L.smul]
  exact L.agree (fun x hx => (Int.mul_ediv_cancel' (h x hx)).symm)

/-- Binary words, coordinate restrictions and squarefree product evaluations.
Repeating a coordinate does not change its product on binary inputs. -/
def word (f : A → X → Bool) (cs : List A) (x : X) : List Bool :=
  cs.map fun a => f a x

def mon (f : A → X → Bool) : List A → X → Int
  | [], _ => 1
  | a::cs, x => (if f a x then 1 else 0) * mon f cs x

def point (f : A → X → Bool) (cs : List A) (bs : List Bool) (x : X) : Int :=
  if word f cs x = bs then 1 else 0

theorem mon_cons (f : A → X → Bool) (a : A) (cs : List A) (x : X) :
    mon f (a::cs) x = (if f a x then 1 else 0) * mon f cs x := rfl

theorem point_true (f : A → X → Bool) (a : A) (cs : List A)
    (bs : List Bool) (x : X) :
    point f (a::cs) (true::bs) x =
      (if f a x then 1 else 0) * point f cs bs x := by
  cases h : f a x <;> simp [point, word, h]

theorem point_false (f : A → X → Bool) (a : A) (cs : List A)
    (bs : List Bool) (x : X) :
    point f (a::cs) (false::bs) x =
      point f cs bs x - (if f a x then 1 else 0) * point f cs bs x := by
  cases h : f a x <;> simp [point, word, h]

/-- The degree-leading product of any pattern indicator has coefficient
a unit. A probe killing strictly lower degrees therefore kills the
indicator exactly when it kills that product, modulo any fixed p. -/
theorem leading (f : A → X → Bool) (L : Probe s) (p : Int)
    (cs : List A) (bs : List Bool) (hlen : bs.length = cs.length)
    (u : X → Int)
    (h : ∀ ds : List A, ds.length < cs.length → p ∣ L.eval (fun x => u x * mon f ds x)) :
    p ∣ L.eval (fun x => u x * point f cs bs x) ↔
      p ∣ L.eval (fun x => u x * mon f cs x) := by
  induction cs generalizing bs u with
  | nil =>
    cases bs with
    | nil => simp [mon, point, word]
    | cons => simp at hlen
  | cons a cs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      let v := fun x => u x * (if f a x then 1 else 0)
      have h' : ∀ ds : List A, ds.length < cs.length → p ∣ L.eval (fun x => v x * mon f ds x) := by
        intro ds hds
        have hz := h (a::ds) (by simp [hds])
        simpa only [v, mon_cons, Int.mul_assoc] using hz
      have major := ih bs hlen v h'
      have low := ih bs hlen u (fun ds hd => h ds (by simp; omega))
      have hz := low.mpr (h cs (by simp))
      cases b with
      | true => simp only [point_true, mon_cons]; simpa only [v, Int.mul_assoc] using major
      | false =>
        simp only [point_false, Int.mul_sub, mon_cons]
        rw [L.sub (fun x => u x * point f cs bs x)
          (fun x => u x * ((if f a x then 1 else 0) * point f cs bs x))]
        simp only [v, Int.mul_assoc] at major
        rw [← major]
        constructor
        · intro hd
          have he := Int.dvd_sub hz hd
          have hcancel : ∀ a b : Int, a - (a - b) = b := by omega
          simpa only [hcancel] using he
        · exact Int.dvd_sub hz

theorem leading_unit (f : A → X → Bool) (L : Probe s) (p : Int)
    (cs : List A) (bs : List Bool) (hlen : bs.length = cs.length)
    (h : ∀ ds : List A, ds.length < cs.length → p ∣ L.eval (mon f ds)) :
    p ∣ L.eval (point f cs bs) ↔ p ∣ L.eval (mon f cs) := by
  simpa using leading f L p cs bs hlen (fun _ => 1) (by simpa using h)

variable {f : A → X → Bool} {p : Int} {v : Nat} {g : List (X → Int)}

/-- A missing pattern at every larger degree reduces all monomial tests
to the low-degree tests. -/
theorem all_degrees (L : Probe s)
    (low : ∀ ds : List A, ds.length ≤ v → p ∣ L.eval (mon f ds))
    (miss : ∀ ds : List A, v < ds.length →
      ∃ bs : List Bool, bs.length = ds.length ∧ ∀ x ∈ s, word f ds x ≠ bs)
    (cs : List A) : p ∣ L.eval (mon f cs) := by
  by_cases hc : cs.length ≤ v
  · exact low cs hc
  obtain ⟨bs,hbs,hne⟩ := miss cs (by omega)
  apply (leading_unit f L p cs bs hbs (fun ds hd => all_degrees L low miss ds)).mp
  rw [L.agree (a := point f cs bs) (b := fun _ => 0)
    (fun x hx => by simp [point,hne x hx]), L.zero]
  exact Int.dvd_zero p
termination_by cs.length

theorem nodup_inj {Y : Type} {w : X → Y} (hd : (s.map w).Nodup) :
    s.Nodup ∧ ∀ x ∈ s, ∀ y ∈ s, w x = w y → x = y := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    obtain ⟨hs,hi⟩ := ih hd.2
    exact ⟨List.nodup_cons.mpr ⟨fun h => hd.1 (List.mem_map_of_mem h), hs⟩, by
      intro x hx y hy he
      rcases List.mem_cons.mp hx with rfl|hx₁ <;> rcases List.mem_cons.mp hy with rfl|hy₁
      · rfl
      · exact False.elim (hd.1 (List.mem_map.mpr ⟨y,hy₁,he.symm⟩))
      · exact False.elim (hd.1 (List.mem_map.mpr ⟨x,hx₁,he⟩))
      · exact hi x hx₁ y hy₁ he⟩

/-- Distinct signatures make point indicators span all integer rows
on the sample. -/
theorem points_span {cs : List A} (L : Probe s) (hd : (s.map (word f cs)).Nodup)
    (hp : ∀ bs : List Bool, bs.length = cs.length → p ∣ L.eval (point f cs bs))
    (u : X → Int) : p ∣ L.eval u := by
  suffices ∀ t : List X, (∀ x ∈ t, x ∈ s) →
      ∀ a : X → Int, (∀ x ∈ s, x ∉ t → a x = 0) → p ∣ L.eval a from
    this s (fun _ h => h) u (fun _ hx hh => False.elim (hh hx))
  intro t
  induction t with
  | nil =>
    intro _ a ha
    rw [L.agree (b := fun _ => 0) (fun x hx => ha x hx (by simp)), L.zero]
    exact Int.dvd_zero p
  | cons y t ih =>
    intro ht a ha
    let b := point f cs (word f cs y)
    have htest := hp (word f cs y) (by simp [word])
    have hrec := ih (fun x hx => ht x (by simp [hx])) (fun x => a x - a y * b x)
      (by
        intro x hx hn
        by_cases h : x = y
        · simp [h,b,point]
        have hne : word f cs x ≠ word f cs y :=
          fun he => h ((nodup_inj hd).2 x hx y (ht y (by simp)) he)
        simp [ha x hx (by simp [h,hn]), b,point,hne])
    rw [L.sub a (fun x => a y * b x), L.smul] at hrec
    have hh : p ∣ L.eval a - a y * L.eval b + a y * L.eval b :=
      Int.dvd_add hrec (Int.dvd_mul_of_dvd_right htest)
    simpa using hh

/-- The arithmetic input to the signature bound. For each short list of
coordinates its binary product is congruent on the sample to an integral
row in the rational span of the same list of generators. -/
def Lifts (f : A → X → Bool) (s : List X) (g : List (X → Int)) (p : Int) (v : Nat) :=
  ∀ ds : List A, ds.length ≤ v →
    ∃ b, Span g b ∧ ∀ x ∈ s, p ∣ mon f ds x - b x

theorem rank_bound {cs : List A} (hd : (s.map (word f cs)).Nodup)
    (hp : 1 < p) (hl : Lifts f s g p v)
    (hc : ∀ L : Probe s, (∀ ds : List A, ds.length ≤ v → p ∣ L.eval (mon f ds)) →
      ∀ ds : List A, ds.length ≤ cs.length → p ∣ L.eval (mon f ds)) :
    s.length ≤ g.length := by
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨L,hL,u,hu⟩ := relation g (nodup_inj hd).1 hh
  obtain ⟨K,hK,z,hz⟩ := L.primitive hp hL u hu
  apply hz
  apply points_span K hd
  intro bs hb
  have low : ∀ ds : List A, ds.length ≤ v → p ∣ K.eval (mon f ds) := by
    intro ds hds
    obtain ⟨b,hb,h⟩ := hl ds hds
    have hmod := K.mod_eq (a := mon f ds) (b := b) h
    simpa [hb.vanish K hK] using hmod
  exact (leading_unit f K p cs bs hb (fun ds h => hc K low ds (Nat.le_of_lt h))).mpr
    (hc K low cs (Nat.le_refl _))

theorem short_bound {cs : List A} (hd : (s.map (word f cs)).Nodup)
    (hp : 1 < p) (hl : Lifts f s g p v) (hlen : cs.length ≤ v) :
    s.length ≤ g.length :=
  rank_bound hd hp hl (fun _ low ds h => low ds (Nat.le_trans h hlen))

theorem missing_bound {cs : List A} (hd : (s.map (word f cs)).Nodup)
    (hp : 1 < p) (hl : Lifts f s g p v)
    (miss : ∀ ds : List A, v < ds.length →
      ∃ bs : List Bool, bs.length = ds.length ∧ ∀ x ∈ s, word f ds x ≠ bs) :
    s.length ≤ g.length :=
  rank_bound hd hp hl (fun L low ds _ => all_degrees L low miss ds)

def binary : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((binary n).map (false :: ·)) ++ ((binary n).map (true :: ·))

theorem binary_length (n : Nat) : (binary n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binary,ih,Nat.pow_succ,Nat.mul_two]

theorem binary_entries (n : Nat) (b : List Bool) (hb : b ∈ binary n) : b.length = n := by
  induction n generalizing b with
  | zero => simp [binary] at hb; simp [hb]
  | succ n ih =>
    simp only [binary,List.mem_append,List.mem_map] at hb
    rcases hb with ⟨b,h,rfl⟩|⟨b,h,rfl⟩ <;> simp [ih b h]

theorem binary_nodup (n : Nat) : (binary n).Nodup := by
  induction n with
  | zero => simp [binary]
  | succ n ih =>
    rw [binary,List.nodup_append]
    have step (b : Bool) : ((binary n).map (b :: ·)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {_ _} h he => h (List.cons.inj he).2) ih
    refine ⟨step false,step true,?_⟩
    intro x hx y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem choose_list {Y : Type} (w : X → Y) (t : List Y)
    (h : ∀ y ∈ t, ∃ x ∈ s, w x = y) :
    ∃ r : List X, (∀ x ∈ r, x ∈ s) ∧ r.map w = t := by
  induction t with
  | nil => exact ⟨[], by simp⟩
  | cons a t ih =>
    obtain ⟨x,hx,he⟩ := h a (by simp)
    obtain ⟨r,hr,hmap⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨x::r,?_, by simp [he,hmap]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact hx
    · exact hr y h

theorem missing_exact (hp : 1 < p) (hl : Lifts f s g p v) (hr : g.length < 2^v)
    (cs : List A) (hcs : cs.length = v) :
    ∃ bs : List Bool, bs.length = v ∧ ∀ x ∈ s, word f cs x ≠ bs := by
  classical
  apply Classical.byContradiction
  intro h
  have hc : ∀ b ∈ binary v, ∃ x ∈ s, word f cs x = b := by
    intro b hb
    exact Classical.byContradiction (fun hn => h ⟨b,binary_entries v b hb,
      fun x hx he => hn ⟨x,hx,he⟩⟩)
  obtain ⟨r,hrs,he⟩ := choose_list (word f cs) _ hc
  have hd : (r.map (word f cs)).Nodup := he.symm ▸ binary_nodup v
  have hl' : Lifts f r g p v := by
    intro ds hds
    obtain ⟨a,ha,h⟩ := hl ds hds
    exact ⟨a,ha,fun x hx => h x (hrs x hx)⟩
  have hle := short_bound hd hp hl' (Nat.le_of_eq hcs)
  have he' := congrArg List.length he
  rw [List.length_map,binary_length] at he'
  omega

/-- Binary signature bound with no missing-pattern hypothesis. The lifts
need only work up to degree v, and g.length may be any integer below 2^v. -/
theorem signature_bound {cs : List A} (hd : (s.map (word f cs)).Nodup)
    (hp : 1 < p) (hl : Lifts f s g p v) (hr : g.length < 2^v) :
    s.length ≤ g.length := by
  apply missing_bound hd hp hl
  intro ds hds
  obtain ⟨bs,hbs,hm⟩ := missing_exact hp hl hr (ds.take v) (by simp;omega)
  refine ⟨bs ++ List.replicate (ds.length - v) false, by simp [hbs];omega, ?_⟩
  intro x hx he
  apply hm x hx
  have ht := congrArg (List.take v) he
  rw [List.take_append_of_le_length (by omega)] at ht
  rw [List.take_of_length_le (Nat.le_of_eq hbs)] at ht
  simpa [word] using ht

/-! ## Varying characteristics

The last counting step in §6 can be done without lattices, by encoding
all subset sums of the substituted indicator coefficient vectors.
This gives an implicit bound with a slightly larger logarithmic factor.
The separating test, and its modulus, may vary with the vector. -/

def sums : List (X → Int) → List (X → Int)
  | [] => [fun _ => 0]
  | a :: t => sums t ++ (sums t).map (fun b x => a x + b x)

theorem length_sums (t : List (X → Int)) : (sums t).length = 2^t.length := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [sums,ih,Nat.pow_succ,Nat.mul_two]

theorem sums_zero (L : Probe s) (t : List (X → Int))
    (h : ∀ a ∈ t, p ∣ L.eval a) : ∀ b ∈ sums t, p ∣ L.eval b := by
  induction t with
  | nil =>
    intro b hb
    simp [sums] at hb
    rw [hb,L.zero]
    exact Int.dvd_zero _
  | cons a t ih =>
    intro b hb
    have ht := ih (fun x hx => h x (by simp [hx]))
    rcases List.mem_append.mp hb with hh|hh
    · exact ht b hh
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    rw [L.add]
    exact Int.dvd_add (h a (by simp)) (ht _ hu)

def Separated (s : List X) : List (X → Int) → Prop
  | [] => True
  | a::t => (∃ (p : Int) (L : Probe s), ¬ p ∣ L.eval a ∧ ∀ b ∈ t, p ∣ L.eval b) ∧
    Separated s t

theorem separated_sums (t : List (X → Int)) (h : Separated s t) :
    ((sums t).map (fun a => s.map a)).Nodup := by
  induction t with
  | nil => simp [sums]
  | cons a t ih =>
    obtain ⟨⟨p,L,ha,ht⟩,hs⟩ := h
    have hi := ih hs
    rw [sums,List.map_append,List.nodup_append,List.map_map]
    refine ⟨hi,?_,?_⟩
    · apply List.pairwise_map.mpr
      have hp := List.pairwise_map.mp hi
      exact hp.imp (fun {b c} hbc he => hbc (List.map_inj_left.mpr (fun x hx => by
        have he' := List.map_inj_left.mp he x hx
        exact Int.add_left_cancel he')))
    · intro u hu v hv he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
      have hag : L.eval b = L.eval (fun x => a x + c x) := L.agree (List.map_inj_left.mp he)
      rw [L.add] at hag
      have hh := Int.dvd_sub (sums_zero L t ht _ hb) (sums_zero L t ht _ hc)
      apply ha
      simpa [hag] using hh

theorem sums_size (t : List (X → Int)) (B : Nat) (x : X)
    (h : ∀ a ∈ t, (a x).natAbs ≤ B) : ∀ b ∈ sums t, (b x).natAbs ≤ t.length * B := by
  induction t with
  | nil => simp [sums]
  | cons a t ih =>
    intro b hb
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons,Nat.succ_mul]
    rcases List.mem_append.mp hb with hh|hh
    · exact Nat.le_trans (ht b hh) (Nat.le_add_right _ _)
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hh
    have h1 := Int.natAbs_add_le (a x) (u x)
    have h2 := h a (by simp)
    have h3 := ht u hu
    change (a x + u x).natAbs ≤ _
    omega

def interval (B : Nat) : List Int :=
  (List.range (2 * B + 1)).map fun (n : Nat) => (n:Int) - B

def box (B : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (interval B).flatMap fun x => (box B n).map (x :: ·)

theorem length_box (B n : Nat) : (box B n).length = (2 * B + 1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (t : List Int) : (t.flatMap fun x => (box B n).map (x :: ·)).length =
        t.length * (box B n).length := by
      induction t with
      | nil => simp
      | cons a t hi => rw [List.flatMap_cons,List.length_append,List.length_map,hi,
          List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [box,h,ih,Nat.pow_succ,Nat.mul_comm]
    simp [interval]

theorem box_entry (s : List X) (B : Nat) (a : X → Int) (h : ∀ x ∈ s, (a x).natAbs ≤ B) :
    s.map a ∈ box B s.length := by
  induction s with
  | nil => simp [box]
  | cons x s ih =>
    rw [List.length_cons,box,List.mem_flatMap]
    refine ⟨a x,?_,List.mem_map.mpr ⟨s.map a,ih (fun y hy => h y (by simp [hy])),rfl⟩⟩
    have hx := h x (by simp)
    exact List.mem_map.mpr ⟨(a x+B).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem length_mono {Y : Type} {u w : List Y} (hd : u.Nodup) (h : ∀ a ∈ u, a ∈ w) :
    u.length ≤ w.length := by
  classical
  induction u generalizing w with
  | nil => simp
  | cons a u ih =>
    have ha := h a (by simp)
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hi := ih (w := w.erase a) hd (fun b hb =>
      (List.mem_erase_of_ne (fun (he : b = a) => hn (he ▸ hb))).mpr (h b (by simp [hb])))
    have hw : w ≠ [] := by intro he; simp [he] at ha
    have hp := List.length_pos_iff.mpr hw
    rw [List.length_erase_of_mem ha] at hi
    simp; omega

/-- A uniform count across different characteristics. No bound on the
moduli, and no assumption of a single common field, is needed. -/
theorem mixed_count (t : List (X → Int)) (h : Separated s t) (B : Nat)
    (hb : ∀ a ∈ t, ∀ x ∈ s, (a x).natAbs ≤ B) :
    2^t.length ≤ (2 * (t.length * B) + 1)^s.length := by
  rw [← length_box,← length_sums t]
  have hd := separated_sums t h
  have hle : ((sums t).map (fun a => s.map a)).length ≤
      (box (t.length * B) s.length).length := by
    apply length_mono hd
    intro b hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact box_entry s _ a (fun x hx => sums_size t B x (fun u hu => hb u hu x hx) a ha)
  simpa using hle

/-- Integral combinations, prior to any denominator clearing. -/
inductive IntegralSpan (t : List (X → Int)) : (X → Int) → Prop where
  | zero : IntegralSpan t (fun _ => 0)
  | basis {a} : a ∈ t → IntegralSpan t a
  | add {a b} : IntegralSpan t a → IntegralSpan t b → IntegralSpan t (fun x => a x + b x)
  | sub {a b} : IntegralSpan t a → IntegralSpan t b → IntegralSpan t (fun x => a x - b x)

def Strict (s : List X) : List (X → Int) → Prop
  | [] => True
  | a::t => (∀ b, IntegralSpan t b → (∀ x ∈ s, a x = b x) → False) ∧ Strict s t

theorem sums_integral (t : List (X → Int)) :
    ∀ b ∈ sums t, IntegralSpan t b := by
  induction t with
  | nil =>
    intro b hb
    simp [sums] at hb
    rw [hb]
    exact .zero
  | cons a t ih =>
    have weaken (b) (hb : IntegralSpan t b) : IntegralSpan (a::t) b := by
      induction hb with
      | zero => exact .zero
      | basis h => exact .basis (List.mem_cons_of_mem _ h)
      | add _ _ i j => exact .add i j
      | sub _ _ i j => exact .sub i j
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact weaken b (ih b h)
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact .add (.basis (by simp)) (weaken c (ih c hc))

theorem strict_sums (t : List (X → Int)) (h : Strict s t) :
    ((sums t).map (fun a => s.map a)).Nodup := by
  induction t with
  | nil => simp [sums]
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := h
    have hi := ih ht
    rw [sums,List.map_append,List.nodup_append,List.map_map]
    refine ⟨hi,?_,?_⟩
    · apply List.pairwise_map.mpr
      have hp := List.pairwise_map.mp hi
      exact hp.imp (fun {b c} hbc he => hbc (List.map_inj_left.mpr (fun x hx => by
        have he' := List.map_inj_left.mp he x hx
        exact Int.add_left_cancel he')))
    · intro u hu v hv he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
      refine ha _ (.sub (sums_integral t b hb) (sums_integral t c hc)) ?_
      intro x hx
      have he' : b x = a x + c x := List.map_inj_left.mp he x hx
      simp [he']

/-- The count also follows from strict integral-span growth alone. This
version applies to the vectors in §6.2 even if a modular functional on
their generated lattice does not extend to the ambient integer lattice. -/
theorem strict_count (t : List (X → Int)) (h : Strict s t) (B : Nat)
    (hb : ∀ a ∈ t, ∀ x ∈ s, (a x).natAbs ≤ B) :
    2^t.length ≤ (2 * (t.length * B) + 1)^s.length := by
  rw [← length_box,← length_sums t]
  have hd := strict_sums t h
  have hle : ((sums t).map (fun a => s.map a)).length ≤
      (box (t.length * B) s.length).length := by
    apply length_mono hd
    intro b hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact box_entry s _ a (fun x hx => sums_size t B x (fun u hu => hb u hu x hx) a ha)
  simpa using hle

/-! ## Rational polynomial evaluations and parity -/

theorem rational_scale (q : Rat) :
    ∃ d : Int, d ≠ 0 ∧ (d : Rat) * q = (q.num : Rat) := by
  refine ⟨q.den,by have := q.den_nz; omega,?_⟩
  have hq := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div] at hq
  have hz : ((q.den:Int):Rat) ≠ 0 := by simp [q.den_nz]
  rw [Rat.mul_comm,← Rat.div_mul_cancel (a := (q.num : Rat)) hz,hq]

/-- A rational value represented with denominator congruent to one. -/
def Residue (p : Int) (q : Rat) (r : Int) :=
  ∃ d b : Int, d % p = 1 ∧ (d : Rat) * q = (b : Rat) ∧ b % p = r % p

theorem rat_shuffle (a b c d : Rat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [Rat.mul_assoc,← Rat.mul_assoc b, Rat.mul_comm b c,Rat.mul_assoc c, Rat.mul_assoc]

theorem Residue.mul (hp : 1 < p) {q z : Rat} {r b : Int} (h : Residue p q r) (h' : Residue p z b) :
    Residue p (q*z) (r*b) := by
  obtain ⟨u,a,hu,ha,he⟩ := h
  obtain ⟨v,c,hv,hc,hf⟩ := h'
  refine ⟨u*v,a*c,?_,?_,?_⟩
  · rw [Int.mul_emod,hu,hv]; exact Int.emod_eq_of_lt (by decide) hp
  · rw [Rat.intCast_mul,rat_shuffle,ha,hc,Rat.intCast_mul]
  · rw [Int.mul_emod,he,hf,← Int.mul_emod]

theorem clear_residue (hp : 1 < p) (z : X → Rat) (r : X → Int) (h : ∀ x ∈ s, Residue p (z x) (r x)) :
    ∃ d : Int, d % p = 1 ∧ ∀ x ∈ s, ∃ b : Int, (d:Rat) * z x = (b:Rat) ∧ b % p = r x % p := by
  induction s with
  | nil => exact ⟨1,Int.emod_eq_of_lt (by decide) hp,by simp⟩
  | cons y s ih =>
    obtain ⟨d,hd,he⟩ := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨u,a,hu,ha,hf⟩ := h y (by simp)
    refine ⟨u*d,by rw [Int.mul_emod,hu,hd]; exact Int.emod_eq_of_lt (by decide) hp,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hxs
    · refine ⟨d*a,?_,?_⟩
      · rw [Int.mul_comm u,Rat.intCast_mul,Rat.mul_assoc,ha,Rat.intCast_mul]
      · rw [Int.mul_emod,hd,Int.one_mul,Int.emod_emod,hf]
    obtain ⟨b,hb,hb'⟩ := he x hxs
    refine ⟨u*b,?_,?_⟩
    · rw [Rat.intCast_mul,Rat.mul_assoc,hb,Rat.intCast_mul]
    · rw [Int.mul_emod,hu,Int.one_mul,Int.emod_emod,hb']


/-- An odd denominator and a prescribed numerator parity. -/
def Parity := Residue 2

theorem Parity.mul {q z : Rat} {r b : Int} (h : Parity q r) (h' : Parity z b) :
    Parity (q*z) (r*b) := Residue.mul (p := 2) (by decide) h h'

/-- Rows in the rational span of integral generators, restricted to s.
The witness b is extended by zero outside s. -/
def Scaled (s : List X) (g : List (X → Int)) (z : X → Rat) :=
  ∃ (d : Int) (b : X → Int), d ≠ 0 ∧ Span g b ∧
    (∀ x ∈ s, (b x:Rat) = (d:Rat) * z x) ∧ ∀ x ∉ s, b x = 0

theorem Scaled.add {z w : X → Rat} (h : Scaled s g z) (k : Scaled s g w) :
    Scaled s g (fun x => z x + w x) := by
  obtain ⟨d,b,hd,hb,he,hb'⟩ := h
  obtain ⟨u,c,hu,hc,hf,hc'⟩ := k
  refine ⟨d*u,fun x => u*b x + d*c x,Int.mul_ne_zero hd hu,
    .add (.smul u hb) (.smul d hc),?_,?_⟩
  · intro x hx
    simp only [Rat.intCast_add,Rat.intCast_mul,he x hx,hf x hx,Rat.mul_add]
    rw [← Rat.mul_assoc, Rat.mul_comm (u:Rat) (d:Rat), Rat.mul_assoc (d:Rat) (u:Rat) (w x)]
  · intro x hx; simp [hb' x hx,hc' x hx]

theorem Scaled.smul {z : X → Rat} (h : Scaled s g z) (a : Rat) :
    Scaled s g (fun x => a * z x) := by
  obtain ⟨d,b,hd,hb,he,hb'⟩ := h
  obtain ⟨u,hu,ha⟩ := rational_scale a
  refine ⟨u*d,fun x => a.num*b x,Int.mul_ne_zero hu hd,.smul a.num hb,?_,?_⟩
  · intro x hx
    rw [Rat.intCast_mul,Rat.intCast_mul,rat_shuffle,ha,he x hx]
  · intro x hx; simp [hb' x hx]

theorem Scaled.residue_lift (hp : 1 < p) {z : X → Rat} {r : X → Int} (h : Scaled s g z)
    (k : ∀ x ∈ s, Residue p (z x) (r x)) :
    ∃ b, Span g b ∧ ∀ x ∈ s, p ∣ r x - b x := by
  classical
  obtain ⟨d,c,hd,hc,he,hc'⟩ := h
  obtain ⟨u,_,hu⟩ := clear_residue hp z r k
  let b := fun x => if x ∈ s then ((u:Rat)*z x).num else 0
  refine ⟨b,Span.clear hd ?_,?_⟩
  · have ht : (fun x => d*b x) = (fun x => u*c x) := by
      funext x
      by_cases hx : x ∈ s
      · obtain ⟨t,ht,_⟩ := hu x hx
        apply Rat.intCast_inj.mp
        simp only [b,if_pos hx,ht,Rat.num_intCast,Rat.intCast_mul,he x hx]
        rw [← ht,← Rat.mul_assoc, Rat.mul_comm (d:Rat) (u:Rat), Rat.mul_assoc]
      · simp [b,hx,hc' x hx]
    rw [ht]
    exact .smul u hc
  · intro x hx
    obtain ⟨t,ht,hr⟩ := hu x hx
    simp only [b,if_pos hx,ht,Rat.num_intCast]
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,hr,Int.sub_self,Int.zero_emod]


theorem Scaled.lift {z : X → Rat} {r : X → Int} (h : Scaled s g z)
    (k : ∀ x ∈ s, Parity (z x) (r x)) :
    ∃ b, Span g b ∧ ∀ x ∈ s, (2:Int) ∣ r x - b x :=
  h.residue_lift (by decide) k

variable {I : Type}

/-- Each variable may have its own cost. The two rules are the only
properties of weighted degree needed in the algebraic argument. -/
structure WeightRules (W : (I → Nat) → Nat → Prop) : Prop where
  unit : W (fun _ => 0) 0
  mul : ∀ {e f : I → Nat} {d t : Nat}, W e d → W f t → W (fun i => e i + f i) (d+t)
  mono : ∀ {e : I → Nat} {d t : Nat}, W e d → d ≤ t → W e t

def powerProduct (u : I → Rat) (e : I → Nat) : List I → Rat
  | [] => 1
  | i :: is => (u i)^(e i) * powerProduct u e is

theorem powerProduct_zero (u : I → Rat) (is : List I) :
    powerProduct u (fun _ => 0) is = 1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [powerProduct,ih]

theorem powerProduct_add (u : I → Rat) (e f : I → Nat) (is : List I) :
    powerProduct u (fun i => e i + f i) is = powerProduct u e is * powerProduct u f is := by
  have hp (q : Rat) (m n : Nat) : q^(m+n) = q^m * q^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [← Nat.add_assoc,Rat.pow_succ,ih,Rat.pow_succ q n,Rat.mul_assoc]
  induction is with
  | nil => simp [powerProduct]
  | cons i is ih =>
    simp only [powerProduct,hp,ih]
    exact rat_shuffle _ _ _ _

/-- Finite rational linear combinations of monomials of weight at most d,
evaluated at the supplied parameter points. -/
inductive Weighted (W : (I → Nat) → Nat → Prop) (is : List I)
    (u : X → I → Rat) (d : Nat) : (X → Rat) → Prop where
  | term {e} (h : W e d) : Weighted W is u d (fun x => powerProduct (u x) e is)
  | add {a b} : Weighted W is u d a → Weighted W is u d b → Weighted W is u d (fun x => a x + b x)
  | smul (q : Rat) {a} : Weighted W is u d a → Weighted W is u d (fun x => q * a x)

variable {W : (I → Nat) → Nat → Prop} {is : List I} {u : X → I → Rat}

theorem Weighted.mul {z w : X → Rat} {d t : Nat} (hW : WeightRules W)
    (h : Weighted W is u d z) (k : Weighted W is u t w) :
    Weighted W is u (d+t) (fun x => z x * w x) := by
  induction h with
  | @term e he =>
    induction k with
    | @term f hf =>
      have h := Weighted.term (is := is) (u := u) (hW.mul he hf)
      simpa only [powerProduct_add] using h
    | add _ _ ih ik => simp only [Rat.mul_add]; exact .add ih ik
    | smul a _ ih =>
      have swap (x y : Rat) : x * (a * y) = a * (x * y) := by
        rw [← Rat.mul_assoc,Rat.mul_comm x a,Rat.mul_assoc]
      simp only [swap]
      exact .smul a ih
  | add _ _ ih ik => simp only [Rat.add_mul]; exact .add ih ik
  | smul a _ ih => simp only [Rat.mul_assoc]; exact .smul a ih

theorem Weighted.mono {z : X → Rat} {d t : Nat} (hW : WeightRules W)
    (h : Weighted W is u d z) (ht : d ≤ t) : Weighted W is u t z := by
  induction h with
  | term he => exact .term (hW.mono he ht)
  | add _ _ i j => exact .add i j
  | smul q _ i => exact .smul q i

def outputProduct (P : A → X → Rat) : List A → X → Rat
  | [], _ => 1
  | a :: cs,x => P a x * outputProduct P cs x

theorem weighted_product {P : A → X → Rat} (hW : WeightRules W)
    (hP : ∀ a, Weighted W is u 1 (P a)) (cs : List A) :
    Weighted W is u cs.length (outputProduct P cs) := by
  induction cs with
  | nil =>
    have h := Weighted.term (is := is) (u := u) hW.unit
    simpa only [powerProduct_zero] using h
  | cons a cs ih =>
    have h := Weighted.mul hW (hP a) ih
    rw [Nat.add_comm] at h
    exact h

theorem parity_product {P : A → X → Rat}
    (h : ∀ a, ∀ x ∈ s, Parity (P a x) (if f a x then 1 else 0))
    (cs : List A) (x : X) (hx : x ∈ s) :
    Parity (outputProduct P cs x) (mon f cs x) := by
  induction cs with
  | nil => exact ⟨1,1,rfl,by simp [outputProduct],rfl⟩
  | cons a cs ih => exact (h a x hx).mul ih

theorem clear_row (z : X → Rat) (s : List X) :
    ∃ (d : Int) (b : X → Int), d ≠ 0 ∧
    (∀ x ∈ s, (b x:Rat) = (d:Rat) * z x) ∧ ∀ x ∉ s, b x = 0 := by
  classical
  induction s with
  | nil => exact ⟨1,fun _ => 0,by decide,by simp⟩
  | cons y s ih =>
    obtain ⟨d,b,hd,he,hb⟩ := ih
    obtain ⟨c,hc,hz⟩ := rational_scale (z y)
    refine ⟨d*c,fun x => if x = y then d*(z y).num else c*b x,Int.mul_ne_zero hd hc,?_,?_⟩
    · intro x hx
      by_cases h : x = y
      · subst x
        simp [Rat.intCast_mul,Rat.mul_assoc,hz]
      · have hxs := (List.mem_cons.mp hx).resolve_left h
        simp only [if_neg h,Rat.intCast_mul,he x hxs]
        rw [Rat.mul_comm (d:Rat) (c:Rat),Rat.mul_assoc]
    · intro x hx
      simp only [List.mem_cons,not_or] at hx
      simp [hx.1,hb x hx.2]

theorem weighted_rows (W : (I → Nat) → Nat → Prop) (is : List I) (u : X → I → Rat)
    (s : List X) (E : List (I → Nat)) (hE : ∀ e, W e v → e ∈ E) :
    ∃ g : List (X → Int), g.length = E.length ∧ ∀ z, Weighted W is u v z → Scaled s g z := by
  classical
  let b (e : I → Nat) := (clear_row (fun x => powerProduct (u x) e is) s).choose_spec.choose
  refine ⟨E.map b,List.length_map _,?_⟩
  intro z hz
  induction hz with
  | @term e he =>
    have h := (clear_row (fun x => powerProduct (u x) e is) s).choose_spec.choose_spec
    exact ⟨_,b e,h.1,.basis (List.mem_map_of_mem (hE e he)),h.2⟩
  | add _ _ i j => exact i.add j
  | smul q _ i => exact i.smul q

/-- Weighted polynomial parity compression, up to the separate numerical
bound on the number of admissible exponent vectors. Valid even when the
number of coordinates is larger than v. -/
theorem parity_compression {P : A → X → Rat} {cs : List A}
    (hW : WeightRules W) (hP : ∀ a, Weighted W is u 1 (P a))
    (h : ∀ a, ∀ x ∈ s, Parity (P a x) (if f a x then 1 else 0))
    (hd : (s.map (word f cs)).Nodup)
    (E : List (I → Nat)) (hE : ∀ e, W e v → e ∈ E) :
    s.length ≤ E.length ∨ 2^v ≤ E.length := by
  obtain ⟨g,hg,hg'⟩ := weighted_rows W is u s E hE
  by_cases hr : g.length < 2^v
  · left
    rw [← hg]
    apply signature_bound hd (p := 2) (by decide) _ hr
    intro ds hds
    exact (hg' _ (Weighted.mono hW (weighted_product hW hP ds) hds)).lift
      (parity_product h ds)
  · right; omega

theorem weighted_parity_bound {P : A → X → Rat} {cs : List A}
    (hW : WeightRules W) (hP : ∀ a, Weighted W is u 1 (P a))
    (h : ∀ a, ∀ x ∈ s, Parity (P a x) (if f a x then 1 else 0))
    (hd : (s.map (word f cs)).Nodup)
    (E : List (I → Nat)) (hE : ∀ e, W e v → e ∈ E) (hv : s.length ≤ 2^v) :
    s.length ≤ E.length :=
  (parity_compression hW hP h hd E hE).elim id (fun h => Nat.le_trans hv h)


/-! ## Full signatures of rational functions (§11) -/

theorem rat_mul_sub (a b c : Rat) : a * (b-c) = a*b - a*c := by
  rw [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,Rat.sub_eq_add_neg]

theorem Residue.complement {z : Rat} {r : Int} (hp : 1 < p) (h : Residue p z r) :
    Residue p (1-z) (1-r) := by
  obtain ⟨d,b,hd,hb,hr⟩ := h
  refine ⟨d,d-b,hd,?_,?_⟩
  · rw [rat_mul_sub,Rat.mul_one,hb,Rat.intCast_sub]
  · rw [Int.sub_emod,hd,hr,Int.sub_emod 1 r p,Int.emod_eq_of_lt (by decide) hp]

theorem Weighted.sub {a b : X → Rat} {v : Nat}
    (ha : Weighted W is u v a) (hb : Weighted W is u v b) :
    Weighted W is u v (fun x => a x - b x) := by
  simpa only [Rat.neg_mul,Rat.one_mul,Rat.sub_eq_add_neg] using ha.add (hb.smul (-1))

theorem scaled_weighted_rows (W : (I → Nat) → Nat → Prop) (is : List I) (u : X → I → Rat)
    (s : List X) (E : List (I → Nat)) (hE : ∀ e, W e v → e ∈ E) (D : X → Rat) :
    ∃ g : List (X → Int), g.length = E.length ∧
      ∀ z, Weighted W is u v z → Scaled s g (fun x => D x * z x) := by
  classical
  let b (e : I → Nat) :=
    (clear_row (fun x => D x * powerProduct (u x) e is) s).choose_spec.choose
  refine ⟨E.map b,List.length_map _,?_⟩
  intro z hz
  induction hz with
  | @term e he =>
    have h := (clear_row (fun x => D x * powerProduct (u x) e is) s).choose_spec.choose_spec
    exact ⟨_,b e,h.1,.basis (List.mem_map_of_mem (hE e he)),h.2⟩
  | add _ _ i j => simp only [Rat.mul_add]; exact i.add j
  | smul q _ i =>
    have hs (x y : Rat) : x * (q*y) = q * (x*y) := by
      rw [← Rat.mul_assoc,Rat.mul_comm x q,Rat.mul_assoc]
    simp only [hs]
    exact i.smul q

/-- Every point indicator has the same product denominator, regardless
of which bits are complemented. No assumption on the valuations of
individual polynomial numerator or denominator values is made. -/
theorem rational_point {P Q : A → X → Rat} (hp : 1 < p) (hW : WeightRules W)
    (hP : ∀ a, Weighted W is u 1 (P a)) (hQ : ∀ a, Weighted W is u 1 (Q a))
    (hn : ∀ a, ∀ x ∈ s, Q a x ≠ 0)
    (h : ∀ a, ∀ x ∈ s, Residue p (P a x / Q a x) (if f a x then 1 else 0))
    (cs : List A) (bs : List Bool) (hl : bs.length = cs.length) :
    ∃ z, Weighted W is u cs.length z ∧ ∀ x ∈ s,
      Residue p (outputProduct (fun a x => (Q a x)⁻¹) cs x * z x) (point f cs bs x) := by
  induction cs generalizing bs with
  | nil =>
    cases bs with
    | cons => simp at hl
    | nil =>
      refine ⟨fun _ => 1,?_,?_⟩
      · have ht := Weighted.term (is := is) (u := u) hW.unit
        simpa only [powerProduct_zero] using ht
      · intro x _
        exact ⟨1,1,Int.emod_eq_of_lt (by decide) hp,by simp [outputProduct],rfl⟩
  | cons a cs ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      obtain ⟨z,hz,hr⟩ := ih bs (by simpa using hl)
      have ha (x : X) (hx : x ∈ s) :
          Residue p ((Q a x)⁻¹ * P a x) (if f a x then 1 else 0) := by
        rw [Rat.mul_comm,← Rat.div_def]
        exact h a x hx
      cases b with
      | true =>
        refine ⟨fun x => P a x * z x,?_,?_⟩
        · have hw := Weighted.mul hW (hP a) hz
          rw [Nat.add_comm] at hw
          exact hw
        · intro x hx
          rw [outputProduct,rat_shuffle,point_true]
          exact Residue.mul hp (ha x hx) (hr x hx)
      | false =>
        refine ⟨fun x => (Q a x - P a x) * z x,?_,?_⟩
        · have hw := Weighted.mul hW ((hQ a).sub (hP a)) hz
          rw [Nat.add_comm] at hw
          exact hw
        · intro x hx
          have ht := Residue.mul hp ((ha x hx).complement hp) (hr x hx)
          rw [outputProduct,rat_shuffle,point_false,rat_mul_sub,Rat.inv_mul_cancel _ (hn a x hx)]
          rw [Int.sub_mul,Int.one_mul] at ht
          exact ht

/-- Weighted form of (11.1). Taking W to bound the total degree by
a times the depth and E to enumerate admissible exponent vectors yields
the ordinary binomial estimate. -/
theorem rational_word_bound {P Q : A → X → Rat} {cs : List A}
    (hp : 1 < p) (hW : WeightRules W)
    (hP : ∀ a, Weighted W is u 1 (P a)) (hQ : ∀ a, Weighted W is u 1 (Q a))
    (hn : ∀ a, ∀ x ∈ s, Q a x ≠ 0)
    (h : ∀ a, ∀ x ∈ s, Residue p (P a x / Q a x) (if f a x then 1 else 0))
    (hd : (s.map (word f cs)).Nodup)
    (E : List (I → Nat)) (hE : ∀ e, W e cs.length → e ∈ E) :
    s.length ≤ E.length := by
  let D := outputProduct (fun a x => (Q a x)⁻¹) cs
  obtain ⟨g,hg,hg'⟩ := scaled_weighted_rows W is u s E hE D
  rw [← hg]
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨L,hL,v,hv⟩ := relation g (nodup_inj hd).1 hh
  obtain ⟨K,hK,y,hy⟩ := L.primitive hp hL v hv
  apply hy
  apply points_span K hd
  intro bs hb
  obtain ⟨z,hz,hr⟩ := rational_point hp hW hP hQ hn h cs bs hb
  obtain ⟨b,hb',he⟩ := (hg' z hz).residue_lift hp (r := point f cs bs) hr
  have hm := K.mod_eq (a := point f cs bs) (b := b) he
  simpa [hb'.vanish K hK] using hm


/-! ## Ordinary total degree and the Pascal bound -/

def total (e : I → Nat) : List I → Nat
  | [] => 0
  | i :: js => e i + total e js

def ordinary (is : List I) (a : Nat) (e : I → Nat) (d : Nat) : Prop :=
  total e is ≤ a*d

theorem ordinary_rules (is : List I) (a : Nat) : WeightRules (ordinary is a) where
  unit := by
    unfold ordinary
    induction is with
    | nil => simp [total]
    | cons i is ih => simpa [total] using ih
  mul {e f d t} he hf := by
    have h (js : List I) : total (fun i => e i + f i) js = total e js + total f js := by
      induction js with
      | nil => rfl
      | cons i js ih => simp only [total,ih]; omega
    unfold ordinary
    rw [h,Nat.mul_add]
    exact Nat.add_le_add he hf
  mono h hl := Nat.le_trans h (Nat.mul_le_mul_left _ hl)

/-- Pascal recurrence for the binomial coefficient (u+d choose u). -/
def simplexCard : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | u+1,d+1 => simplexCard u (d+1) + simplexCard (u+1) d

section
variable [DecidableEq I]

def simplex : List I → Nat → List (I → Nat)
  | [],_ => [fun _ => 0]
  | _::_,0 => [fun _ => 0]
  | i::js,d+1 =>
    ((simplex js (d+1)).map fun e j => if j = i then 0 else e j) ++
    ((simplex (i::js) d).map fun e j => if j = i then e j + 1 else e j)

theorem simplex_length (is : List I) (d : Nat) :
    (simplex is d).length = simplexCard is.length d := by
  induction is generalizing d with
  | nil => rw [simplex,List.length_nil,simplexCard]; rfl
  | cons i js ih =>
    induction d with
    | zero => simp [simplex,simplexCard]
    | succ d hd =>
      rw [simplex,List.length_append,List.length_map,List.length_map,ih,hd,
        List.length_cons,simplexCard]

omit [DecidableEq I] in
theorem total_le {e f : I → Nat} (h : ∀ i, e i ≤ f i) (js : List I) :
    total e js ≤ total f js := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons i js ih => exact Nat.add_le_add (h i) ih

omit [DecidableEq I] in
theorem total_entry (e : I → Nat) (is : List I) (i : I) (h : i ∈ is) :
    e i ≤ total e is := by
  induction is with
  | nil => simp at h
  | cons j js ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem simplex_mem (is : List I) (d : Nat) (e : I → Nat) (h : total e is ≤ d)
    (hz : ∀ j ∉ is, e j = 0) : e ∈ simplex is d := by
  induction is generalizing d e with
  | nil =>
    have he : e = (fun _ => 0) := funext fun j => hz j (by simp)
    simp [simplex,he]
  | cons i js ih =>
    induction d generalizing e with
    | zero =>
      have he : e = (fun _ => 0) := by
        funext j
        by_cases hj : j ∈ i::js
        · exact Nat.eq_zero_of_le_zero (Nat.le_trans (total_entry e _ j hj) h)
        · exact hz j hj
      simp [simplex,he]
    | succ d hd =>
      rw [simplex,List.mem_append]
      by_cases hi : e i = 0
      · left
        refine List.mem_map.mpr ⟨e,ih _ e (by simpa [total,hi] using h) ?_,?_⟩
        · intro j hj
          by_cases hj' : j = i
          · exact hj' ▸ hi
          · exact hz j (by simp [hj,hj'])
        · funext j
          by_cases hj : j = i <;> simp [hj,hi]
      · right
        let f := fun j => if j = i then e j - 1 else e j
        have hf : ∀ j, f j ≤ e j := by intro j; unfold f; split <;> omega
        have hs : total f (i::js) ≤ d := by
          have hle := total_le hf js
          rw [total] at h ⊢
          have he : f i = e i - 1 := by simp [f]
          omega
        refine List.mem_map.mpr ⟨f,hd f hs (fun j hj =>
          Nat.eq_zero_of_le_zero (Nat.le_trans (hf j) (Nat.le_of_eq (hz j hj)))),?_⟩
        funext j
        by_cases hj : j = i
        · simp [f,hj]; omega
        · simp [f,hj]

end

/-- Bound (11.1), for numerator and denominator degrees at most a. -/
theorem rational_binomial_bound {P Q : A → X → Rat} {cs : List A} {a : Nat}
    (hp : 1 < p) (hi : ∀ i, i ∈ is)
    (hP : ∀ b, Weighted (ordinary is a) is u 1 (P b))
    (hQ : ∀ b, Weighted (ordinary is a) is u 1 (Q b))
    (hn : ∀ b, ∀ x ∈ s, Q b x ≠ 0)
    (h : ∀ b, ∀ x ∈ s, Residue p (P b x / Q b x) (if f b x then 1 else 0))
    (hd : (s.map (word f cs)).Nodup) :
    s.length ≤ simplexCard is.length (a*cs.length) := by
  classical
  rw [← simplex_length is (a*cs.length)]
  exact rational_word_bound hp (ordinary_rules is a) hP hQ hn h hd _
    (fun e he => simplex_mem is _ e he (fun j hj => False.elim (hj (hi j))))

end TensorLimits.Signatures
