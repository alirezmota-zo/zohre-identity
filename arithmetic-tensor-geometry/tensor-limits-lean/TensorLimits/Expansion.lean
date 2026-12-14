import TensorLimits.Records

/-! Existence of profiles and expansion semantics for finite, feed-forward
masked graphs. Different edges may share their source and both children. -/

namespace TensorLimits.Records

open TensorLimits.Depth

variable {V E I X : Type} {g : Graph V E I}

/-- Vertices are labelled by a height decreasing at every child.
An input vertex has no competing input or nonleaf production. -/
structure DAG (g : Graph V E I) where
  vars : List I
  edges : List E
  all_vars : ∀ i, i ∈ vars
  all_edges : ∀ e, e ∈ edges
  rank : V → Nat
  decreases : ∀ e v, v ∈ g.kids e → rank v < rank (g.src e)
  exclusive : ∀ a i, node g a = g.leaf i → a = .inr i

/-- A finite covering list of all expansions of bounded height. Invalid
expressions are harmless in this list, since the minimum is taken over Good. -/
def DAG.cover (G : DAG g) : Nat → List (Tree E I)
  | 0 => []
  | n+1 =>
    let L := G.cover n
    G.vars.map (fun i => [.inr i]) ++
      G.edges.flatMap (fun e => [[.inl e]] ++ L.map (fun s => .inl e :: s) ++
        L.flatMap (fun s => L.map (fun t => .inl e :: (s ++ t))))

theorem DAG.covers (G : DAG g) {v : V} {s : Tree E I}
    (hs : Good g v s) (n : Nat) (h : G.rank v < n) : s ∈ G.cover n := by
  induction hs generalizing n with
  | input i =>
    cases n with
    | zero => omega
    | succ n => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,G.all_vars i,rfl⟩)
  | const e he =>
    cases n with
    | zero => omega
    | succ n =>
      rw [cover]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,G.all_edges e,
        List.mem_append_left _ (List.mem_append_left _ (by simp))⟩)
  | @unary e v s he hs ih =>
    cases n with
    | zero => omega
    | succ n =>
      have := G.decreases e v (by simp [he])
      rw [cover]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,G.all_edges e,
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,ih n (by omega),rfl⟩))⟩)
  | @binary e v w s t he hs ht ih jh =>
    cases n with
    | zero => omega
    | succ n =>
      have := G.decreases e v (by simp [he])
      have := G.decreases e w (by simp [he])
      rw [cover]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,G.all_edges e,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,ih n (by omega),
          List.mem_map.mpr ⟨t,jh n (by omega),rfl⟩⟩)⟩)

private theorem choose_min {α : Type} (R : α → Prop) (f : α → Int) (L : List α)
    (h : ∃ a ∈ L, R a) : ∃ a ∈ L, R a ∧ ∀ b ∈ L, R b → f a ≤ f b := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases hL : ∃ b ∈ L, R b
    · obtain ⟨b,hb,hb',hm⟩ := ih hL
      by_cases ha : R a ∧ f a ≤ f b
      · refine ⟨a,List.mem_cons_self,ha.1,?_⟩
        intro c hc hc'
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Int.le_refl _
        · exact Int.le_trans ha.2 (hm c hc hc')
      · refine ⟨b,List.mem_cons_of_mem _ hb,hb',?_⟩
        intro c hc hc'
        rcases List.mem_cons.mp hc with rfl | hc
        · have : ¬f c ≤ f b := fun e => ha ⟨hc',e⟩
          omega
        · exact hm c hc hc'
    · obtain ⟨b,hb,hb'⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨_,List.mem_cons_self,hb',?_⟩
        intro c hc hc'
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Int.le_refl _
        · exact (hL ⟨c,hc,hc'⟩).elim
      · exact (hL ⟨b,hb,hb'⟩).elim

private theorem best (G : DAG g) (v : V) (R : Tree E I → Prop) (f : Tree E I → Int)
    (h : ∃ s, Good g v s ∧ R s) :
    ∃ s, Good g v s ∧ R s ∧ ∀ t, Good g v t → R t → f s ≤ f t := by
  obtain ⟨s,hs,hr⟩ := h
  obtain ⟨t,_,⟨ht,hr'⟩,hm⟩ := choose_min (fun s => Good g v s ∧ R s) f
    (G.cover (G.rank v + 1)) ⟨s,G.covers hs _ (by omega),hs,hr⟩
  exact ⟨t,ht,hr',fun u hu hru => hm u (G.covers hu _ (by omega)) ⟨hu,hru⟩⟩

theorem DAG.leaf_only (G : DAG g) (i : I) (s : Tree E I)
    (h : Good g (g.leaf i) s) : s = [.inr i] := by
  generalize hv : g.leaf i = v at h
  cases h with
  | input j => exact congrArg (fun a => [a]) (G.exclusive (.inr j) i hv.symm)
  | const e _ => cases G.exclusive (.inl e) i hv.symm
  | unary e _ _ => cases G.exclusive (.inl e) i hv.symm
  | binary e _ _ _ => cases G.exclusive (.inl e) i hv.symm


private theorem local_best (G : DAG g) (l : V → Prop) (b : V → Int) (v : V) :
    ∃ n : Int, (∀ i, v = g.leaf i → n = b v) ∧
      (∀ s, Good g v s → Alive g l s → n ≤ mass (weight g b) s) ∧
      ((∃ s, Good g v s ∧ Alive g l s) →
        ∃ s, Good g v s ∧ Alive g l s ∧ mass (weight g b) s = n) := by
  by_cases h : ∃ s, Good g v s ∧ Alive g l s
  · obtain ⟨s,hs,hl,hm⟩ := best G v _ (mass (weight g b)) h
    refine ⟨_,?_,hm,fun _ => ⟨s,hs,hl,rfl⟩⟩
    intro i hv
    subst v
    rw [G.leaf_only i s hs]
    simp [mass,weight]
  · exact ⟨b v,fun _ _ => rfl,fun s hs hl => (h ⟨s,hs,hl⟩).elim,fun h' => (h h').elim⟩

private theorem through_best (G : DAG g) (l : V → Prop) (m : V → Int) (v : V) :
    ∃ t : Int, -1 ≤ t ∧
      (∀ s, Good g g.root s → Alive g l s → (∃ a ∈ s, node g a = v) →
        -t ≤ mass (weight g m) s) ∧
      (0 ≤ t → ∃ s, Good g g.root s ∧ Alive g l s ∧
        mass (weight g m) s = -t ∧ ∃ a ∈ s, node g a = v) := by
  by_cases h : ∃ s, Good g g.root s ∧ Alive g l s ∧ ∃ a ∈ s, node g a = v
  · obtain ⟨s,hs,⟨hl,ho⟩,hm⟩ := best G g.root _ (mass (weight g m)) h
    refine ⟨max (-1) (-mass (weight g m) s),by omega,?_,?_⟩
    · intro u hu hl' ho'
      have := hm u hu ⟨hl',ho'⟩
      omega
    · intro h
      exact ⟨s,hs,hl,by omega,ho⟩
  · exact ⟨-1,by omega,fun s hs hl ho => (h ⟨s,hs,hl,ho⟩).elim,by omega⟩

/-- Existence of a profile is a consequence of acyclicity and finiteness.
Every initial assignment of leaf exponents and nonzero support is allowed. -/
theorem profile_exists (G : DAG g) (l : V → Prop) (b : V → Int) :
    ∃ P : Profile g, P.live = l ∧ ∀ i, P.m (g.leaf i) = b (g.leaf i) := by
  let m := fun v => Classical.choose (local_best G l b v)
  have hm := fun v => Classical.choose_spec (local_best G l b v)
  have hw : weight g m = weight g b := by
    funext a
    cases a with
    | inl => rfl
    | inr i => exact (hm (g.leaf i)).1 i rfl
  let t := fun v => Classical.choose (through_best G l m v)
  have ht := fun v => Classical.choose_spec (through_best G l m v)
  have hmin (v : V) (h : 0 ≤ t v) :
      ∃ s, Good g v s ∧ Alive g l s ∧ mass (weight g m) s = m v := by
    obtain ⟨s,hs,hl,_,a,ha,hv⟩ := (ht v).2.2 h
    obtain ⟨p,c,r,rfl,hc,_⟩ := splice hs ha
    rw [alive_append,alive_append] at hl
    rw [hw]
    exact (hm v).2.2 ⟨_,hv ▸ hc,hl.1.2⟩
  have hlo (v : V) (s : Tree E I) (hs : Good g v s) (hl : Alive g l s) :
      m v ≤ mass (weight g m) s := by
    rw [hw]
    exact (hm v).2.1 s hs hl
  exact ⟨⟨m,t,l,fun v => (ht v).1,hlo,
    fun s hs hl a ha => (ht _).2.1 s hs hl ⟨a,ha,rfl⟩,
    fun v => (ht v).2.2,hmin⟩,rfl,fun i => (hm _).1 i rfl⟩


def atomUnit (k : E → Rat) : Sum E I → Rat
  | .inl e => k e
  | .inr _ => 1

def atomValue (g : Graph V E I) (k : E → Rat) (x : I → Rat) : Sum E I → Rat
  | .inl e => k e * (2 : Rat)^(g.coeff e)
  | .inr i => x i

def ordinary (g : Graph V E I) (k : E → Rat) (x : I → Rat) (Ts : List (Tree E I)) :=
  sum (product (atomValue g k x)) Ts

theorem unit_local (k : E → Rat) (hk : ∀ e, Local (k e)) (s : Tree E I) :
    Local (product (atomUnit k) s) := by
  apply product_local
  intro a
  cases a with
  | inl e => exact hk e
  | inr => exact Local.one

structure Represents (P : Profile g) (x z : I → Rat) : Prop where
  edge_live : ∀ e, P.live (g.src e)
  support : ∀ i, P.live (g.leaf i) ↔ x i ≠ 0
  parameter : ∀ i, x i ≠ 0 →
    x i = (2 : Rat)^(P.m (g.leaf i)) * (1 + 2*z i)

theorem represents_exists (G : DAG g) (x : I → Rat) :
    ∃ P : Profile g, ∃ z : I → Rat, (∀ i, Local (z i)) ∧ Represents P x z := by
  classical
  obtain ⟨m,z,hz,hf⟩ := decompose x
  let l := fun v => ∀ i, v = g.leaf i → x i ≠ 0
  let b := fun v => if h : ∃ i, v = g.leaf i then m (Classical.choose h) else 0
  obtain ⟨P,hl,hm⟩ := profile_exists G l b
  have uniq (v : V) (i j : I) (hi : v = g.leaf i) (hj : v = g.leaf j) : i = j :=
    Sum.inr.inj (G.exclusive (.inr i) j (hi.symm.trans hj))
  refine ⟨P,z,hz,?_,?_,?_⟩
  · intro e
    rw [hl]
    intro i hi
    cases G.exclusive (.inl e) i hi
  · intro i
    rw [hl]
    refine ⟨fun h => h i rfl,?_⟩
    intro hi j hj
    rw [← uniq _ i j rfl hj]
    exact hi
  · intro i hi
    have h : ∃ j, g.leaf i = g.leaf j := ⟨i,rfl⟩
    have hv : b (g.leaf i) = m i := by
      simp only [b,dif_pos h]
      rw [uniq _ (Classical.choose h) i (Classical.choose_spec h) rfl]
    rw [hm,hv]
    simpa only [Depth.support, if_neg hi, Rat.one_mul] using hf i

theorem value_eq (P : Profile g) (k : E → Rat) (x z : I → Rat)
    (h : Represents P x z) (s : Tree E I) :
    value P (product (atomUnit k)) z s = product (atomValue g k x) s := by
  classical
  induction s with
  | nil => simp [value,Alive,term,units,product,mass,inputs]
  | cons a s ih =>
    unfold value at ih ⊢
    change _ = atomValue g k x a * product (atomValue g k x) s
    rw [← ih,alive_cons]
    by_cases hs : Alive g P.live s
    · rw [if_pos hs]
      cases a with
      | inl e =>
        rw [if_pos ⟨h.edge_live e,hs⟩]
        simp only [atomValue,atomUnit,term,weight,inputs,product,mass,
          Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
        grind
      | inr i =>
        by_cases hi : x i = 0
        · have h' : ¬P.live (node g (.inr i)) := fun hu => (h.support i).mp hu hi
          rw [if_neg (fun he => h' he.1),atomValue,hi,Rat.zero_mul]
        · rw [if_pos ⟨(h.support i).mpr hi,hs⟩]
          simp only [atomValue,atomUnit,term,weight,inputs,product,mass,units,h.parameter i hi,
            Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
          grind
    · rw [if_neg hs,if_neg (fun he => hs he.2),Rat.mul_zero]

theorem eval_eq (P : Profile g) (k : E → Rat) (x z : I → Rat)
    (h : Represents P x z) (Ts : List (Tree E I)) :
    eval P Ts (product (atomUnit k)) z = ordinary g k x Ts := by
  unfold eval ordinary
  rw [funext (value_eq P k x z h)]



noncomputable section
open Classical

def choices (G : DAG g) (v : V) : List (Sum E I) :=
  (G.vars.map Sum.inr ++ G.edges.map Sum.inl).filter (fun a => decide (node g a = v))

def subtrees (L : V → List (Tree E I)) : List V → List (Tree E I)
  | [] => [[]]
  | v::vs => (L v).flatMap (fun s => (subtrees L vs).map (fun t => s ++ t))

def children (g : Graph V E I) : Sum E I → List V
  | .inl e => g.kids e
  | .inr _ => []

def unfoldAt (G : DAG g) (L : V → List (Tree E I)) (v : V) : List (Tree E I) :=
  (choices G v).flatMap (fun a => (subtrees L (children g a)).map (fun s => a :: s))

def expand (G : DAG g) : Nat → V → List (Tree E I)
  | 0 => fun _ => []
  | n+1 => unfoldAt G (expand G n)

theorem good_cons (L : V → List (Tree E I)) (hl : ∀ v, ∀ s ∈ L v, Good g v s)
    (a : Sum E I) (s : Tree E I) (hs : s ∈ subtrees L (children g a)) :
    Good g (node g a) (a :: s) := by
  cases a with
  | inr i =>
    simp [children,subtrees] at hs
    subst s
    exact Good.input i
  | inl e =>
    rcases kids_cases g e with he | ⟨v,he⟩ | ⟨v,w,he⟩
    · simp [children,subtrees,he] at hs
      subst s
      exact Good.const e he
    · simp [children,subtrees,he] at hs
      exact Good.unary e he (hl v s hs)
    · simp [children,subtrees,he] at hs
      obtain ⟨u,hu,t,ht,rfl⟩ := hs
      exact Good.binary e he (hl v u hu) (hl w t ht)

theorem expand_good (G : DAG g) (n : Nat) (v : V) :
    ∀ s ∈ expand G n v, Good g v s := by
  induction n generalizing v with
  | zero => simp [expand]
  | succ n ih =>
    intro s hs
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    have he : node g a = v := of_decide_eq_true (List.mem_filter.mp ha).2
    rw [← he]
    exact good_cons _ ih a u hu

def step (G : DAG g) (k : E → Rat) (x : I → Rat) (f : V → Rat) (v : V) : Rat :=
  sum (fun a => atomValue g k x a * product f (children g a)) (choices G v)

def Circuit (G : DAG g) (k : E → Rat) (x : I → Rat) (f : V → Rat) : Prop :=
  ∀ v, f v = step G k x f v

theorem subtrees_value (g : Graph V E I) (k : E → Rat) (x : I → Rat)
    (L : V → List (Tree E I)) (vs : List V) :
    ordinary g k x (subtrees L vs) =
      product (fun v => ordinary g k x (L v)) vs := by
  induction vs with
  | nil => simp [ordinary,subtrees,sum,product,Rat.add_zero]
  | cons v vs ih =>
    rw [subtrees,product,← ih]
    exact sum_cartesian _ _ _ _ _ _ (product_append _)

private theorem sum_flat {α β : Type} (f : β → Rat) (g : α → List β) (l : List α) :
    sum f (l.flatMap g) = sum (fun a => sum f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,sum_append,ih,sum]

theorem unfold_value (G : DAG g) (k : E → Rat) (x : I → Rat)
    (L : V → List (Tree E I)) (v : V) :
    ordinary g k x (unfoldAt G L v) =
      step G k x (fun w => ordinary g k x (L w)) v := by
  unfold step unfoldAt ordinary
  rw [sum_flat]
  apply congrArg (fun f => sum f (choices G v))
  funext a
  rw [sum_map]
  simp only [product,sum_factor]
  rw [← show ordinary g k x (subtrees L (children g a)) =
      product (fun v => sum (product (atomValue g k x)) (L v)) (children g a) from
      subtrees_value _ _ _ _ _]
  rfl


private theorem sum_eq {α : Type} (f k : α → Rat) (l : List α)
    (h : ∀ a ∈ l, f a = k a) : sum f l = sum k l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sum,sum,h _ (by simp),ih (fun b hb => h _ (by simp [hb]))]

private theorem product_eq {α : Type} (f k : α → Rat) (l : List α)
    (h : ∀ a ∈ l, f a = k a) : product f l = product k l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [product,product,h _ (by simp),ih (fun b hb => h _ (by simp [hb]))]

theorem step_congr (G : DAG g) (k : E → Rat) (x : I → Rat)
    (v : V) {f f' : V → Rat} (h : ∀ w, G.rank w < G.rank v → f w = f' w) :
    step G k x f v = step G k x f' v := by
  unfold step
  apply sum_eq
  intro a ha
  apply congrArg (fun t => atomValue g k x a * t)
  apply product_eq
  intro w hw
  have he : node g a = v := of_decide_eq_true (List.mem_filter.mp ha).2
  rw [← he] at h
  cases a with
  | inl e => exact h w (G.decreases e w hw)
  | inr i => simp [children] at hw

theorem expansion_value (G : DAG g) (k : E → Rat) (x : I → Rat)
    (f : V → Rat) (hf : Circuit G k x f) (v : V) (n : Nat) (h : G.rank v < n) :
    ordinary g k x (expand G n v) = f v := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rw [expand,unfold_value]
    exact (step_congr G k x v (f':=f) (fun w hw => ih w (by omega))).trans (hf v).symm

theorem expansion_stable (G : DAG g) (k : E → Rat) (x : I → Rat)
    (v : V) (n m : Nat) (hn : G.rank v < n) (hm : G.rank v < m) :
    ordinary g k x (expand G n v) = ordinary g k x (expand G m v) := by
  induction n generalizing v m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [expand,unfold_value]
      exact step_congr G k x v (fun w hw => ih w m (by omega) (by omega))

theorem circuit_exists (G : DAG g) (k : E → Rat) (x : I → Rat) :
    ∃ f, Circuit G k x f := by
  refine ⟨fun v => ordinary g k x (expand G (G.rank v + 1) v),?_⟩
  intro v
  change ordinary g k x (expand G (G.rank v + 1) v) = _
  rw [expand,unfold_value]
  exact step_congr G k x v
    (fun w hw => expansion_stable G k x w (G.rank v) (G.rank w + 1) hw (by omega))

def expansions (G : DAG g) : List (Tree E I) := expand G (G.rank g.root + 1) g.root

theorem expansions_good (G : DAG g) : ∀ s ∈ expansions G, Good g g.root s :=
  expand_good _ _ _

/-- One profile and one collection of odd-unit digits work simultaneously
for every input mask. The graph is evaluated by the local circuit equations,
with no constraints on fan-out or the number of summands. -/
theorem compile_circuit (G : DAG g) (x : I → Rat) :
    ∃ P : Profile g, ∃ z : I → Rat, (∀ i, Local (z i)) ∧ Represents P x z ∧
      ∀ Q : Profile g, SameRecord Q P →
      ∀ k : E → Rat, (∀ e, Local (k e)) → ∀ f, Circuit G k x f →
        Agree ((compile Q (expansions G) (product (atomUnit k))).eval z) (f g.root) := by
  obtain ⟨P,z,hz,hr⟩ := represents_exists G x
  refine ⟨P,z,hz,hr,?_⟩
  intro Q hq k hk f hf
  have h := compile_agrees Q P hq (expansions G) (expansions_good G)
    (product (atomUnit k)) (unit_local k hk) z hz
  rw [eval_eq P k x z hr,expansions,expansion_value G k x f hf _ _ (by omega)] at h
  exact h




/-- A rational has valuation n if its unit is congruent to one modulo two. -/
def Valuation (q : Rat) (n : Int) : Prop :=
  ∃ z, Local z ∧ q = 2^n * (1+2*z)

theorem Valuation.unique {q : Rat} {n m : Int} (h : Valuation q n) (h' : Valuation q m) :
    n = m := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,h'⟩ := h'
  exact valuation_unique hx hy (h.symm.trans h')

theorem Valuation.nz {q : Rat} {n : Int} (h : Valuation q n) : q ≠ 0 := by
  obtain ⟨z,hz,he⟩ := h
  intro h
  have hi : 1 + 2*z = 0 := by
    have hh := congrArg (fun x => (2 : Rat)^(-n)*x) (he.symm.trans h)
    dsimp only at hh
    rw [← Rat.mul_assoc,← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
      show -n+n = 0 by omega, Rat.zpow_zero,Rat.one_mul,Rat.mul_zero] at hh
    exact hh
  exact unit_odd z hz _ Local.zero (by rw [hi,Rat.mul_zero])

theorem Valuation.mul {q r : Rat} {n m : Int} (h : Valuation q n) (h' : Valuation r m) :
    Valuation (q*r) (n+m) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,h'⟩ := h'
  refine ⟨x+y+2*(x*y),(hx.add hy).add (Local.two.mul (hx.mul hy)),?_⟩
  rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0),h,h']
  grind

/-- Coefficients may be arbitrary nonzero rationals. This normalises them
before zero-one masks are applied. -/
theorem coefficient_data (c : E → Rat) (h : ∀ e, c e ≠ 0) :
    ∃ (m : E → Int) (k : E → Rat), (∀ e, Valuation (k e) 0) ∧
      ∀ e, c e = k e * 2^(m e) := by
  obtain ⟨m,z,hz,he⟩ := decompose c
  refine ⟨m, fun e => 1+2*z e, fun e => ⟨z e,hz e,by simp⟩,?_⟩
  intro e
  have hv := he e
  rw [Depth.support,if_neg (h e),Rat.one_mul] at hv
  exact hv.trans (Rat.mul_comm _ _)

theorem mask_local (k : E → Rat) (hk : ∀ e, Valuation (k e) 0) (mask : E → Bool) (e : E) :
    Local (if mask e then k e else 0) := by
  split
  · obtain ⟨z,hz,h⟩ := hk e
    rw [h,Rat.zpow_zero,Rat.one_mul]
    exact Local.one.add (Local.two.mul hz)
  · exact Local.zero

theorem tree_valuation (P : Profile g) (k : E → Rat) (hk : ∀ e, Valuation (k e) 0)
    (x z : I → Rat) (h : Represents P x z) (hz : ∀ i, Local (z i)) (s : Tree E I)
    (hl : Alive g P.live s) :
    Valuation (product (atomValue g k x) s) (mass (weight g P.m) s) := by
  induction s with
  | nil => exact ⟨0,Local.zero,by simp [product,mass,Rat.add_zero]⟩
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := alive_cons.mp hl
    rw [product,mass]
    apply Valuation.mul _ (ih hs)
    cases a with
    | inl e =>
      obtain ⟨u,hu,he⟩ := hk e
      refine ⟨u,hu,?_⟩
      rw [atomValue,weight,he,Rat.zpow_zero,Rat.one_mul,Rat.mul_comm]
    | inr i => exact ⟨z i,hz i,h.parameter i ((h.support i).mp ha)⟩

theorem alive_iff (P : Profile g) (k : E → Rat) (hk : ∀ e, Valuation (k e) 0)
    (x z : I → Rat) (h : Represents P x z) (hz : ∀ i, Local (z i)) (s : Tree E I) :
    Alive g P.live s ↔ product (atomValue g k x) s ≠ 0 := by
  refine ⟨fun hl => (tree_valuation P k hk x z h hz s hl).nz,?_⟩
  intro hn
  by_cases hl : Alive g P.live s
  · exact hl
  · rw [← value_eq P k x z h s, value,if_neg hl] at hn
    exact (hn rfl).elim

/-- The signed charges correspond to the actual rational products before
masking. Their lower bounds are tight for every active vertex. -/
theorem charge_spec (P : Profile g) (k : E → Rat) (hk : ∀ e, Valuation (k e) 0)
    (x z : I → Rat) (h : Represents P x z) (hz : ∀ i, Local (z i)) (v : V) :
    -1 ≤ P.t v ∧
    (∀ s, Good g g.root s → (∃ a ∈ s, node g a = v) →
      ∀ n, Valuation (product (atomValue g k x) s) n → -P.t v ≤ n) ∧
    (0 ≤ P.t v → ∃ s, Good g g.root s ∧ (∃ a ∈ s, node g a = v) ∧
      Valuation (product (atomValue g k x) s) (-P.t v)) := by
  refine ⟨P.tlo v,?_,?_⟩
  · rintro s hs ⟨a,ha,rfl⟩ n hn
    have hl := (alive_iff P k hk x z h hz s).mpr hn.nz
    rw [hn.unique (tree_valuation P k hk x z h hz s hl)]
    exact through_vertex P hs hl ha
  · intro hv
    obtain ⟨s,hs,hl,he,ha⟩ := P.attained v hv
    exact ⟨s,hs,ha,he ▸ tree_valuation P k hk x z h hz s hl⟩


theorem choices_mem (G : DAG g) (a : Sum E I) : a ∈ choices G (node g a) := by
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true rfl⟩
  cases a with
  | inr i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,G.all_vars i,rfl⟩)
  | inl e => exact List.mem_append_right _ (List.mem_map.mpr ⟨e,G.all_edges e,rfl⟩)

theorem good_expand (G : DAG g) {s : Tree E I} {v : V} (hs : Good g v s)
    (n : Nat) (hn : G.rank v < n) : s ∈ expand G n v := by
  induction hs generalizing n with
  | input i =>
    cases n with
    | zero => omega
    | succ n =>
      exact List.mem_flatMap.mpr ⟨.inr i, choices_mem G (.inr i),
        List.mem_map.mpr ⟨[], by simp [children,subtrees],rfl⟩⟩
  | const e he =>
    cases n with
    | zero => omega
    | succ n =>
      exact List.mem_flatMap.mpr ⟨.inl e, choices_mem G (.inl e),
        List.mem_map.mpr ⟨[], by simp [children,he,subtrees],rfl⟩⟩
  | @unary e v s he hs ih =>
    cases n with
    | zero => omega
    | succ n =>
      have := G.decreases e v (by simp [he])
      exact List.mem_flatMap.mpr ⟨.inl e, choices_mem G (.inl e),
        List.mem_map.mpr ⟨s, by simpa [children,he,subtrees] using ih n (by omega), rfl⟩⟩
  | @binary e v w s t he hs ht ih jh =>
    cases n with
    | zero => omega
    | succ n =>
      have := G.decreases e v (by simp [he])
      have := G.decreases e w (by simp [he])
      refine List.mem_flatMap.mpr ⟨.inl e, choices_mem G (.inl e),
        List.mem_map.mpr ⟨s++t, ?_, rfl⟩⟩
      simp only [children,he,subtrees]
      exact List.mem_flatMap.mpr ⟨s,ih n (by omega),List.mem_map.mpr ⟨t,
        List.mem_flatMap.mpr ⟨t,jh n (by omega),
          List.mem_map.mpr ⟨[],by simp, List.append_nil _⟩⟩,rfl⟩⟩

theorem expansions_iff (G : DAG g) (s : Tree E I) :
    s ∈ expansions G ↔ Good g g.root s :=
  ⟨expansions_good G s,fun h => good_expand G h _ (by omega)⟩

/-- The same profile works for the entire masked family, and the polynomial
can be compiled from any other profile agreeing on the finite record. -/
theorem masked_family (G : DAG g) (k : E → Rat) (hk : ∀ e, Valuation (k e) 0)
    (x : I → Rat) :
    ∃ P : Profile g, ∃ z : I → Rat, (∀ i, Local (z i)) ∧ Represents P x z ∧
      ∀ Q : Profile g, SameRecord Q P → ∀ mask : E → Bool,
      let u := fun e => if mask e then k e else 0
      ∀ f, Circuit G u x f →
        Agree ((compile Q (expansions G) (product (atomUnit u))).eval z) (f g.root) := by
  obtain ⟨P,z,hz,hr,h⟩ := compile_circuit G x
  exact ⟨P,z,hz,hr,fun Q hq mask => h Q hq _ (mask_local k hk mask)⟩

end
end TensorLimits.Records

