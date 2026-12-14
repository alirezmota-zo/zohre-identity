import TensorLimits.Depth

/-!
Local valuation records for Section 9. Expansion trees are in prefix order.
The grammar uses vertex labels, so independent occurrences may select
different branches, including at a repeated child of one summand.
-/
namespace TensorLimits.Records

open TensorLimits.Depth

structure Graph (V E I : Type) where
  root : V
  leaf : I → V
  src : E → V
  kids : E → List V
  coeff : E → Int
  arity : ∀ e, (kids e).length ≤ 2

variable {V E I : Type} {g : Graph V E I}

abbrev Tree (E I : Type) := List (Sum E I)

def node (g : Graph V E I) : Sum E I → V
  | .inl e => g.src e
  | .inr i => g.leaf i

def weight (g : Graph V E I) (m : V → Int) : Sum E I → Int
  | .inl e => g.coeff e
  | .inr i => m (g.leaf i)

def Alive (g : Graph V E I) (live : V → Prop) (s : Tree E I) :=
  ∀ a ∈ s, live (node g a)

inductive Good (g : Graph V E I) : V → Tree E I → Prop where
  | input (i : I) : Good g (g.leaf i) [.inr i]
  | const (e : E) (he : g.kids e = []) : Good g (g.src e) [.inl e]
  | unary (e : E) {v : V} {s : Tree E I} (he : g.kids e = [v])
      (h : Good g v s) : Good g (g.src e) (.inl e :: s)
  | binary (e : E) {v w : V} {s t : Tree E I} (he : g.kids e = [v,w])
      (hs : Good g v s) (ht : Good g w t) :
      Good g (g.src e) (.inl e :: (s ++ t))

/-- Local and through-vertex minima. Lower bounds and attainment
specify the minima even when some branches have zero value. -/
structure Profile (g : Graph V E I) where
  m : V → Int
  t : V → Int
  live : V → Prop
  tlo : ∀ v, -1 ≤ t v
  lower : ∀ v s, Good g v s → Alive g live s → m v ≤ mass (weight g m) s
  through : ∀ s, Good g g.root s → Alive g live s → ∀ a ∈ s,
    -t (node g a) ≤ mass (weight g m) s
  attained : ∀ v, 0 ≤ t v → ∃ s, Good g g.root s ∧ Alive g live s ∧
    mass (weight g m) s = -t v ∧ ∃ a ∈ s, node g a = v
  minimum : ∀ v, 0 ≤ t v → ∃ s, Good g v s ∧ Alive g live s ∧
    mass (weight g m) s = m v

def modulus (t : Int) : Int := (2 : Int) ^ ((t.toNat+1).log2 + 1)

def tau (g : Graph V E I) (t : V → Int) (e : E) : Int :=
  (g.kids e).foldr (fun v r => min (t v) r) (t (g.src e))

def delta (P : Profile g) (e : E) : Int :=
  g.coeff e + mass P.m (g.kids e) - P.m (g.src e) - P.t (g.src e)

def threshold (P : Profile g) (e : E) : Int :=
  (delta P e + tau g P.t e) % modulus (tau g P.t e) - tau g P.t e

def SameRecord (P Q : Profile g) : Prop :=
  P.t = Q.t ∧ ∀ e, 0 ≤ tau g P.t e →
    (delta P e = threshold P e ↔ delta Q e = threshold Q e) ∧ threshold P e = threshold Q e

def inputs : Tree E I → List I
  | [] => []
  | .inl _ :: s => inputs s
  | .inr i :: s => i :: inputs s

noncomputable section
open Classical

def piece (P : Profile g) (u : Tree E I → Rat) (s : Tree E I) : Poly I :=
  if Alive g P.live s ∧ mass (weight g P.m) s ≤ 0 then
    .mul (.c (u s)) (approx (mass (weight g P.m) s) (inputs s))
  else .c 0

def compile (P : Profile g) (Ts : List (Tree E I)) (u : Tree E I → Rat) : Poly I :=
  psum (piece P u) Ts

def value (P : Profile g) (u : Tree E I → Rat) (z : I → Rat) (s : Tree E I) : Rat :=
  if Alive g P.live s then u s * term z (mass (weight g P.m) s) (inputs s) else 0

def eval (P : Profile g) (Ts : List (Tree E I)) (u : Tree E I → Rat) (z : I → Rat) :=
  sum (value P u z) Ts



theorem modulus_lt (t : Int) : t < modulus t := by
  have h := Nat.lt_log2_self (n := t.toNat + 1)
  unfold modulus
  have he := Int.natCast_pow 2 ((t.toNat+1).log2+1)
  change ((2^((t.toNat+1).log2+1) : Nat):Int) = (2 : Int)^_ at he
  rw [← he]
  omega

theorem modulus_dvd {t u : Int} (h : t ≤ u) : modulus t ∣ modulus u := by
  have hl : (t.toNat + 1).log2 ≤ (u.toNat + 1).log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (n:=t.toNat+1) (by omega)) (by omega))
  refine ⟨2 ^ ((u.toNat + 1).log2 - (t.toNat + 1).log2),?_⟩
  unfold modulus
  rw [← Int.pow_add]
  congr 1
  omega

theorem tau_le (g : Graph V E I) (t : V → Int) (e : E) :
    tau g t e ≤ t (g.src e) ∧ ∀ v ∈ g.kids e, tau g t e ≤ t v := by
  unfold tau
  induction g.kids e with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldr_cons]
    refine ⟨by omega, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · omega
    · have := ih.2 u hu; omega

theorem neg_tau (g : Graph V E I) (t : V → Int) (e : E) (r : Int)
    (h : -t (g.src e) ≤ r) (h' : ∀ v ∈ g.kids e, -t v ≤ r) :
    -tau g t e ≤ r := by
  unfold tau
  generalize g.kids e = vs at *
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    have h₁ := h' v (by simp)
    have h₂ := ih (fun w hw => h' w (List.mem_cons_of_mem v hw))
    rw [List.foldr_cons]
    omega

theorem threshold_eq (P Q : Profile g) (ht : P.t = Q.t)
    (hm : ∀ v, 0 ≤ P.t v → P.m v % modulus (P.t v) = Q.m v % modulus (P.t v))
    (e : E) (h : 0 ≤ tau g P.t e) : threshold P e = threshold Q e := by
  let T := tau g P.t e
  let B := modulus T
  have hm' (v : V) (hv : T ≤ P.t v) : P.m v % B = Q.m v % B := by
    have hd : B ∣ modulus (P.t v) := modulus_dvd hv
    rw [← Int.emod_emod_of_dvd (P.m v) hd,← Int.emod_emod_of_dvd (Q.m v) hd,
      hm v (Int.le_trans h hv)]
  have hs (vs : List V) (hv : ∀ v ∈ vs, T ≤ P.t v) :
      mass P.m vs % B = mass Q.m vs % B := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [mass,mass,Int.add_emod,Int.add_emod (Q.m v),
        hm' v (hv v (by simp)),ih (fun w hw => hv w (by simp [hw]))]
  obtain ⟨h₁,h₂⟩ := tau_le g P.t e
  unfold threshold delta
  rw [← ht]
  have he : (g.coeff e + mass P.m (g.kids e)) % B =
      (g.coeff e + mass Q.m (g.kids e)) % B := by
    rw [Int.add_emod,Int.add_emod _ (mass Q.m _),hs _ h₂]
  have he' : (g.coeff e + mass P.m (g.kids e) - P.m (g.src e)) % B =
      (g.coeff e + mass Q.m (g.kids e) - Q.m (g.src e)) % B := by
    rw [Int.sub_emod,Int.sub_emod _ (Q.m _),he,hm' _ h₁]
  rw [Int.add_emod,Int.add_emod (g.coeff e + mass Q.m _ - _ - _),
    Int.sub_emod,Int.sub_emod (g.coeff e + mass Q.m _ - _),he']

variable {s t : Tree E I} {v : V} {a : Sum E I}

theorem Good.root (h : Good g v s) : ∃ a ∈ s, node g a = v := by
  cases h <;> exact ⟨_,List.mem_cons_self,rfl⟩

theorem splice (h : Good g v s) (ha : a ∈ s) :
    ∃ l b r : Tree E I, s = l ++ (a :: b) ++ r ∧ Good g (node g a) (a :: b) ∧
      ∀ u, Good g (node g a) u → Good g v (l ++ u ++ r) := by
  induction h with
  | input i =>
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨[],[],[],rfl,Good.input _,fun u hu => by simpa using hu⟩
  | const e he =>
    simp only [List.mem_singleton] at ha
    subst a
    exact ⟨[],[],[],rfl,Good.const e he,fun u hu => by simpa using hu⟩
  | @unary e v s he hs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨[],s,[],by simp,Good.unary e he hs,fun u hu => by simpa using hu⟩
    obtain ⟨l,b,r,rfl,hb,hh⟩ := ih ha
    exact ⟨.inl e :: l,b,r,rfl,hb,fun u hu => Good.unary e he (hh u hu)⟩
  | @binary e v w s t he hs ht ih jh =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨[],s++t,[],by simp,Good.binary e he hs ht,fun u hu => by simpa using hu⟩
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨l,b,r,rfl,hb,hh⟩ := ih ha
      exact ⟨.inl e :: l,b,r++t,by simp,hb,
        fun u hu => by simpa using Good.binary e he (hh u hu) ht⟩
    · obtain ⟨l,b,r,rfl,hb,hh⟩ := jh ha
      exact ⟨.inl e :: (s++l),b,r,by simp,hb,
        fun u hu => by simpa using Good.binary e he hs (hh u hu)⟩


theorem alive_append {l : V → Prop} : Alive g l (s ++ t) ↔ Alive g l s ∧ Alive g l t := by
  simp only [Alive,List.mem_append]
  grind

theorem alive_cons {l : V → Prop} :
    Alive g l (a :: s) ↔ l (node g a) ∧ Alive g l s := by
  simp [Alive]

theorem active_live (P : Profile g) (v : V) (hv : 0 ≤ P.t v) : P.live v := by
  obtain ⟨s,h,hl,_⟩ := P.minimum v hv
  obtain ⟨a,ha,rfl⟩ := h.root
  exact hl a ha

theorem kids_cases (g : Graph V E I) (e : E) :
    g.kids e = [] ∨ (∃ v, g.kids e = [v]) ∨ ∃ v w, g.kids e = [v,w] := by
  have h := g.arity e
  cases he : g.kids e with
  | nil => exact .inl rfl
  | cons v vs =>
    cases vs with
    | nil => exact .inr (.inl ⟨_,rfl⟩)
    | cons w ws =>
      have hz : ws = [] := by
        rw [he,List.length_cons,List.length_cons] at h
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst ws
      exact .inr (.inr ⟨_,_,rfl⟩)

def Opt (g : Graph V E I) (m : V → Int) (e : E) :=
  g.coeff e + mass m (g.kids e)

theorem build (P : Profile g) (e : E) (h : 0 ≤ tau g P.t e) :
    ∃ s, Good g (g.src e) s ∧ Alive g P.live s ∧
    mass (weight g P.m) s = Opt g P.m e ∧
    ∀ v ∈ g.kids e, ∃ a ∈ s, node g a = v := by
  obtain ⟨h₁,h₂⟩ := tau_le g P.t e
  have hl := active_live P _ (Int.le_trans h h₁)
  unfold Opt
  rcases kids_cases g e with he | ⟨v,he⟩ | ⟨v,w,he⟩
  · exact ⟨_,Good.const e he,by simpa [Alive,node] using hl,
      by simp [weight,mass,he], by simp [he]⟩
  · obtain ⟨s,hs,ha,hm⟩ := P.minimum v (Int.le_trans h (h₂ v (by simp [he])))
    refine ⟨_,Good.unary e he hs,alive_cons.mpr ⟨hl,ha⟩,by simp [mass,he,weight,hm],?_⟩
    simp only [he,List.mem_singleton]
    intro u hu
    obtain ⟨a,ha,he⟩ := hs.root
    exact ⟨a,List.mem_cons_of_mem _ ha,he.trans hu.symm⟩
  · obtain ⟨s,hs,ha,hm⟩ := P.minimum v (Int.le_trans h (h₂ v (by simp [he])))
    obtain ⟨t,ht,hb,hn⟩ := P.minimum w (Int.le_trans h (h₂ w (by simp [he])))
    refine ⟨_,Good.binary e he hs ht,alive_cons.mpr ⟨hl,alive_append.mpr ⟨ha,hb⟩⟩,
      by simp [mass,he,weight,mass_append,hm,hn],?_⟩
    simp [he]
    obtain ⟨i,hi,hi'⟩ := hs.root
    obtain ⟨j,hj,hj'⟩ := ht.root
    exact ⟨.inr ⟨i,.inl hi,hi'⟩,.inr ⟨j,.inr hj,hj'⟩⟩

theorem sub_lower (P : Profile g) (e : E) (s : Tree E I)
    (h : Good g v (.inl e :: s)) (hl : Alive g P.live (.inl e :: s)) :
    Opt g P.m e ≤ mass (weight g P.m) (.inl e :: s) := by
  unfold Opt
  have ha := (alive_cons.mp hl).2
  cases h with
  | const _ he => simp [he,mass,weight]
  | unary _ he hs =>
    simp only [he,mass,weight]
    have := P.lower _ _ hs ha
    omega
  | binary _ he hs ht =>
    simp only [he,mass,mass_append,weight]
    obtain ⟨h₁,h₂⟩ := alive_append.mp ha
    have := P.lower _ _ hs h₁
    have := P.lower _ _ ht h₂
    omega


theorem through_vertex (P : Profile g) (h : Good g g.root s) (hl : Alive g P.live s)
    (ha : a ∈ s) : -P.t (node g a) ≤ mass (weight g P.m) s := P.through s h hl a ha

theorem through_kids (P : Profile g) (e : E) (h : Good g g.root s)
    (hl : Alive g P.live s) (he : Sum.inl e ∈ s) :
    -tau g P.t e ≤ mass (weight g P.m) s := by
  apply neg_tau _ _ _ _ (through_vertex P h hl he)
  obtain ⟨l,b,r,hs,hb,_⟩ := splice h he
  have hm : ∀ v ∈ g.kids e, ∃ a ∈ b, node g a = v := by
    change Good g (g.src e) (.inl e :: b) at hb
    generalize g.src e = v at hb
    cases hb with
    | const _ he => simp [he]
    | unary _ he h => simpa [he] using h.root
    | binary _ he h h' =>
      intro w hw
      simp [he] at hw
      rcases hw with rfl | rfl
      · obtain ⟨i,hi,hi'⟩ := h.root
        exact ⟨i,List.mem_append.mpr (.inl hi),hi'⟩
      · obtain ⟨i,hi,hi'⟩ := h'.root
        exact ⟨i,List.mem_append.mpr (.inr hi),hi'⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := hm v hv
  exact through_vertex P h hl (a:=a) (by rw [hs]; simp [ha])

/-- Substituting the minimum subtree at a marked occurrence gives one
direction of the exact through-summand formula. -/
theorem delta_le (P : Profile g) (e : E) (h : Good g g.root s)
    (hl : Alive g P.live s) (he : Sum.inl e ∈ s) (hs : mass (weight g P.m) s ≤ 0) :
    delta P e ≤ mass (weight g P.m) s := by
  have h₀ : -P.t (g.src e) ≤ mass (weight g P.m) s := through_vertex P h hl he
  obtain ⟨u,hu,hl',hm⟩ := P.minimum (g.src e) (by omega)
  obtain ⟨l,b,r,rfl,hb,hc⟩ := splice h he
  rw [alive_append,alive_append] at hl
  have h₁ := sub_lower P e b hb hl.1.2
  have h₂ := hc u hu
  have h₃ : Alive g P.live (l ++ u ++ r) := alive_append.mpr
    ⟨alive_append.mpr ⟨hl.1.1,hl'⟩,hl.2⟩
  obtain ⟨a,ha,ha'⟩ := hu.root
  have h₄ := through_vertex P h₂ h₃ (a:=a) (by simp [ha])
  rw [ha'] at h₄
  simp only [mass_append] at h₄ ⊢
  unfold delta
  unfold Opt at h₁
  omega

/-- Replacing a marked subtree in a through-minimiser by a chosen edge
with optimal children gives the complementary inequality. -/
theorem delta_lower (P : Profile g) (e : E) (h : 0 ≤ tau g P.t e) :
    -tau g P.t e ≤ delta P e := by
  have h₀ := Int.le_trans h (tau_le g P.t e).1
  obtain ⟨s,hs,hl,hm,a,ha,hv⟩ := P.attained _ h₀
  obtain ⟨l,b,r,rfl,hb,hc⟩ := splice hs ha
  rw [alive_append,alive_append] at hl
  have h₁ := P.lower _ _ hb hl.1.2
  rw [hv] at h₁
  obtain ⟨u,hu,hl',hu',hf⟩ := build P e h
  have h₂ := hc u (by rw [hv]; exact hu)
  have h₃ : Alive g P.live (l ++ u ++ r) := alive_append.mpr
    ⟨alive_append.mpr ⟨hl.1.1,hl'⟩,hl.2⟩
  have h₄ : -tau g P.t e ≤ mass (weight g P.m) (l ++ u ++ r) := by
    have h₅ (v : V) (hv : ∃ a ∈ u, node g a = v) :
        -P.t v ≤ mass (weight g P.m) (l ++ u ++ r) := by
      obtain ⟨a,ha,rfl⟩ := hv
      exact through_vertex P h₂ h₃ (a:=a) (by simp [ha])
    exact neg_tau g P.t e _ (h₅ _ hu.root) (fun v hv => h₅ v (hf v hv))
  simp only [mass_append] at h₄ hm
  unfold delta
  unfold Opt at hu'
  omega

theorem feasible (P : Profile g) (e : E) (h : 0 ≤ tau g P.t e) :
    threshold P e ≤ delta P e := by
  have h₁ := delta_lower P e h
  have h₂ := modulus_lt (tau g P.t e)
  have h₃ : 0 < modulus (tau g P.t e) := by omega
  unfold threshold
  by_cases h₀ : delta P e + tau g P.t e < modulus (tau g P.t e)
  · rw [Int.emod_eq_of_lt (by omega) h₀]
    omega
  · have := Int.emod_lt_of_pos (delta P e + tau g P.t e) h₃
    omega


def slack (P : Profile g) : Sum E I → Int
  | .inl e => Opt g P.m e - P.m (g.src e)
  | .inr _ => 0

theorem telescope (P : Profile g) (h : Good g v s) :
    mass (weight g P.m) s = P.m v + mass (slack P) s := by
  induction h with
  | input i => simp [mass,weight,slack]
  | const e he => simp only [mass,weight,slack,Opt,he]; omega
  | unary e he _ ih => simp only [mass,weight,slack,Opt,he]; omega
  | binary e he _ _ ih jh => simp only [mass,weight,slack,Opt,he,mass_append]; omega

theorem root_minimum (P : Profile g) (h : 0 ≤ P.t g.root) : P.m g.root = -P.t g.root := by
  obtain ⟨s,hs,hl,hm,_⟩ := P.attained _ h
  have h₁ := P.lower _ _ hs hl
  obtain ⟨u,hu,hl',hu'⟩ := P.minimum _ h
  obtain ⟨a,ha,ha'⟩ := hu.root
  have h₂ := through_vertex P hu hl' ha
  rw [ha'] at h₂
  omega

theorem SameRecord.symm {P Q : Profile g} (hr : SameRecord P Q) : SameRecord Q P := by
  refine ⟨hr.1.symm,?_⟩
  intro e h
  obtain ⟨h₁,h₂⟩ := hr.2 e (by rw [hr.1]; exact h)
  exact ⟨h₁.symm,h₂.symm⟩

theorem SameRecord.slack_eq {P Q : Profile g} (hr : SameRecord P Q)
    (h : Good g g.root s) (hl : Alive g P.live s) (hs : mass (weight g P.m) s ≤ 0)
    (a : Sum E I) (ha : a ∈ s) : slack P a = slack Q a := by
  cases a with
  | inr i => rfl
  | inl e =>
    have hd := delta_le P e h hl ha hs
    have hn := through_kids P e h hl ha
    have h₀ : 0 ≤ tau g P.t e := by omega
    obtain ⟨h₁,h₂⟩ := hr.2 e h₀
    have ht : delta P e = threshold P e := by
      have := modulus_lt (tau g P.t e)
      have := delta_lower P e h₀
      unfold threshold
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have h₃ := h₁.mp ht
    have h₄ : delta P e = delta Q e := ht.trans (h₂.trans h₃.symm)
    unfold delta at h₄
    rw [hr.1] at h₄
    simp only [slack,Opt]
    omega

theorem mass_congr {α : Type} (s : List α) (f k : α → Int)
    (h : ∀ a ∈ s, f a = k a) : mass f s = mass k s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [mass,mass,h a (by simp),ih (fun b hb => h b (by simp [hb]))]

theorem reconstruct (P Q : Profile g) (hr : SameRecord P Q)
    (h : Good g g.root s) (hl : Alive g P.live s) (hs : mass (weight g P.m) s ≤ 0) :
    Alive g Q.live s ∧ mass (weight g P.m) s = mass (weight g Q.m) s := by
  have ht (a : Sum E I) (ha : a ∈ s) : 0 ≤ P.t (node g a) := by
    have := through_vertex P h hl ha
    omega
  obtain ⟨a,ha,hv⟩ := h.root
  have hp := ht a ha
  rw [hv] at hp
  have hq : 0 ≤ Q.t g.root := by rw [← hr.1]; exact hp
  refine ⟨fun a ha => active_live Q _ (by rw [← hr.1]; exact ht a ha),?_⟩
  rw [telescope P h,telescope Q h,root_minimum P hp,root_minimum Q hq,hr.1,
    mass_congr s (slack P) (slack Q) (hr.slack_eq h hl hs)]


theorem piece_eq (P Q : Profile g) (hr : SameRecord P Q)
    (h : Good g g.root s) (u : Tree E I → Rat) : piece P u s = piece Q u s := by
  unfold piece
  split
  next ha =>
    obtain ⟨hl,he⟩ := reconstruct P Q hr h ha.1 ha.2
    rw [if_pos ⟨hl,he ▸ ha.2⟩, he]
  next ha =>
    split
    next hb =>
      obtain ⟨hl,he⟩ := reconstruct Q P hr.symm h hb.1 hb.2
      exact (ha ⟨hl,he ▸ hb.2⟩).elim
    next => rfl

theorem compile_eq (P Q : Profile g) (hr : SameRecord P Q)
    (Ts : List (Tree E I)) (hu : ∀ s ∈ Ts, Good g g.root s)
    (u : Tree E I → Rat) : compile P Ts u = compile Q Ts u := by
  unfold compile
  induction Ts with
  | nil => rfl
  | cons s Ts ih =>
    rw [psum,psum,piece_eq P Q hr (hu s (by simp)) u,
      ih (fun t ht => hu t (by simp [ht]))]

theorem piece_agree (P : Profile g) (s : Tree E I) (u : Tree E I → Rat)
    (hu : ∀ s, Local (u s)) (z : I → Rat) (hz : ∀ i, Local (z i)) :
    Agree ((piece P u s).eval z) (value P u z s) := by
  have h := (approx_agrees z hz (mass (weight g P.m) s) (inputs s)).scale (hu s)
  unfold piece value
  by_cases h₀ : Alive g P.live s
  · rw [if_pos h₀]
    by_cases h₁ : mass (weight g P.m) s ≤ 0
    · rw [if_pos ⟨h₀,h₁⟩]
      exact h
    · rw [if_neg (fun hc => h₁ hc.2)]
      simpa only [approx,if_neg h₁,Poly.eval,Rat.mul_zero] using h
  · rw [if_neg h₀,if_neg (fun hc => h₀ hc.1)]
    exact Agree.refl 0

theorem compile_agrees (P Q : Profile g) (hr : SameRecord P Q)
    (Ts : List (Tree E I)) (hu : ∀ s ∈ Ts, Good g g.root s)
    (u : Tree E I → Rat) (hu' : ∀ s, Local (u s)) (z : I → Rat) (hz : ∀ i, Local (z i)) :
    Agree ((compile P Ts u).eval z) (eval Q Ts u z) := by
  rw [compile_eq P Q hr Ts hu u]
  exact psum_agree Ts _ _ _ (fun s => piece_agree Q s u hu' z hz)

theorem inputs_mem (s : Tree E I) (i : I) (hi : i ∈ inputs s) : Sum.inr i ∈ s := by
  induction s with
  | nil => simp [inputs] at hi
  | cons a s ih =>
    cases a with
    | inl _ => exact List.mem_cons_of_mem _ (ih hi)
    | inr j =>
      rw [inputs,List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hi)

theorem compile_wdeg (P : Profile g)
    (Ts : List (Tree E I)) (hu : ∀ s ∈ Ts, Good g g.root s)
    (u : Tree E I → Rat) (w : I → Nat) (D : Nat)
    (hw : ∀ i, w i * ((P.t (g.leaf i)).toNat + 1) ≤ D) :
    (compile P Ts u).wdeg w ≤ D := by
  unfold compile
  induction Ts with
  | nil => exact Nat.zero_le _
  | cons s Ts ih =>
    apply Nat.max_le.mpr
    refine ⟨?_,ih (fun t ht => hu t (by simp [ht]))⟩
    unfold piece
    split
    next ha =>
      simp only [Poly.wdeg,Nat.zero_add]
      apply approx_wdeg
      intro i hi
      apply Nat.le_trans _ (hw i)
      apply Nat.mul_le_mul_left
      have ht := through_vertex P (hu _ (by simp)) ha.1 (inputs_mem s i hi)
      simp only [node] at ht
      omega
    next => exact Nat.zero_le _

end
end TensorLimits.Records
