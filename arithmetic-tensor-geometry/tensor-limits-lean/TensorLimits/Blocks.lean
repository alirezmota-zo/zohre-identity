import Std

/-!
# Power blocks
Cubic arrays over the rationals, their ordinary tensor rank, and the two
parts of the power-block obstruction. The assumption on powers of one fixed
cube is separated from the uniform assertion about varying catalogues.
All little-oh assertions are stated using positive integer reciprocals.
-/

namespace TensorLimits.Blocks

abbrev Cube (n : Nat) := Fin n → Fin n → Fin n → Rat

/-- Sum over an initial interval of natural numbers. -/
def total {α : Type} [Zero α] [Add α] (f : Nat → α) : Nat → α
  | 0 => 0
  | n+1 => total f n + f n

theorem total_delta (a : Rat) (i n : Nat) :
    total (fun j => if j = i then a else (0 : Rat)) n = if i < n then a else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    by_cases e : n = i
    · subst n; simp [Rat.zero_add]
    · simp only [if_neg e, Rat.add_zero]
      have h : i < n ↔ i < n+1 := by omega
      simp only [h]

/-- Decomposition using exactly the stated number of terms, allowing zero terms. -/
inductive HasCP {n : Nat} : Cube n → Nat → Prop
  | nil : HasCP (fun _ _ _ => 0) 0
  | cons {T : Cube n} {r : Nat} (x y z : Fin n → Rat) (h : HasCP T r) :
      HasCP (fun i j k => x i * y j * z k + T i j k) (r+1)

theorem cp_add {n r s : Nat} {A B : Cube n} (ha : HasCP A r) (hb : HasCP B s) :
    HasCP (fun i j k => A i j k + B i j k) (r+s) := by
  induction ha with
  | nil => simpa [Rat.zero_add] using hb
  | @cons T t x y z _ ih =>
    simpa only [Rat.add_assoc, Nat.succ_add] using HasCP.cons x y z ih

theorem cp_total {n r m : Nat} {F : Nat → Cube n}
    (h : ∀ i, HasCP (F i) r) :
    HasCP (fun x y z => total (fun i => F i x y z) m) (m*r) := by
  induction m with
  | zero => simp only [total, Nat.zero_mul]; exact HasCP.nil
  | succ m ih => rw [Nat.succ_mul]; exact cp_add ih (h m)

theorem cp_single {n : Nat} (x y z : Fin n → Rat) :
    HasCP (fun i j k => x i * y j * z k) 1 := by
  simpa only [Rat.add_zero] using HasCP.cons x y z HasCP.nil

theorem cp_slice {n : Nat} (A : Cube n) : HasCP A (n*n) := by
  let g : Nat → Nat → Cube n := fun a b i j k =>
      if a = i.val then (if b = j.val then A i j k else 0) else 0
  have hg (a b : Nat) : HasCP (g a b) 1 := by
    let u := fun i : Fin n => if a = i.val then (1 : Rat) else 0
    let v := fun j : Fin n => if b = j.val then (1 : Rat) else 0
    let w := fun k : Fin n =>
      if h : a < n then (if h' : b < n then A ⟨a,h⟩ ⟨b,h'⟩ k else 0) else 0
    have he : g a b = fun i j k => u i * v j * w k := by
      funext i j k
      by_cases hi : a = i.val
      · subst a
        by_cases hj : b = j.val
        · subst b; simp [g, u, v, w, Rat.one_mul]
        · simp [g, u, v, hj, Rat.zero_mul]
      · simp [g, u, hi, Rat.zero_mul]
    rw [he]; exact cp_single u v w
  let f : Nat → Cube n := fun a i j k => total (fun b => g a b i j k) n
  have hf (a : Nat) : HasCP (f a) n := by
    simpa only [Nat.mul_one] using cp_total (m:=n) (hg a)
  have he : A = fun i j k => total (fun a => f a i j k) n := by
    funext i j k
    have h (a : Nat) : f a i j k = if a = i.val then A i j k else 0 := by
      by_cases ha : a = i.val
      · simp [f, g, ha, total_delta]
      · have h0 : total (fun _ => (0 : Rat)) n = 0 := by
          simpa using total_delta 0 0 n
        simp [f, g, ha, h0]
    simp only [h]
    simp [total_delta]
  rw [he]; exact cp_total hf

theorem leastNat (P : Nat → Prop) {r : Nat} (h : P r) :
    ∃ t, P t ∧ ∀ s, P s → t ≤ s := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases e : ∃ s, s < r ∧ P s
    · obtain ⟨s, hs, hp⟩ := e
      exact ih s hs hp
    · exact ⟨r, h, fun s hs => Nat.le_of_not_lt fun hsr => e ⟨s, hsr, hs⟩⟩

noncomputable def rank {n : Nat} (A : Cube n) : Nat :=
  Classical.choose (leastNat (HasCP A) (cp_slice A))

theorem rank_spec {n : Nat} (A : Cube n) :
    HasCP A (rank A) ∧ ∀ s, HasCP A s → rank A ≤ s :=
  Classical.choose_spec (leastNat (HasCP A) (cp_slice A))

theorem rank_le_square {n : Nat} (A : Cube n) : rank A ≤ n*n :=
  (rank_spec A).2 _ (cp_slice A)

theorem rank_add {n : Nat} (A B : Cube n) :
    rank (fun i j k => A i j k + B i j k) ≤ rank A + rank B :=
  (rank_spec _).2 _ (cp_add (rank_spec A).1 (rank_spec B).1)

structure Linear (n m : Nat) where
  map : (Fin n → Rat) → Fin m → Rat
  plus : ∀ f g i, map (fun x => f x + g x) i = map f i + map g i
  smul : ∀ (q : Rat) f i, map (fun x => q * f x) i = q * map f i

theorem Linear.zero {n m : Nat} (L : Linear n m) (i) : L.map (fun _ => 0) i = 0 := by
  simpa only [Rat.zero_mul] using L.smul 0 (fun _ => 0) i

structure Image (n m : Nat) where
  x : Linear n m
  y : Linear n m
  z : Linear n m

def Image.apply {n m : Nat} (L : Image n m) (A : Cube n) : Cube m :=
  fun i j k => L.x.map (fun a => L.y.map (fun b => L.z.map (A a b) k) j) i

theorem Image.cp {n m r : Nat} (L : Image n m) {A : Cube n} (h : HasCP A r) :
    HasCP (L.apply A) r := by
  induction h with
  | nil =>
    have hz : L.apply (fun _ _ _ => 0) = (fun _ _ _ => 0) := by
      funext i j k; simp only [Image.apply, Linear.zero]
    rw [hz]; exact HasCP.nil
  | @cons A r x y z h ih =>
    have he : L.apply (fun a b c => x a * y b * z c + A a b c) =
        fun i j k => L.x.map x i * L.y.map y j * L.z.map z k + L.apply A i j k := by
      funext i j k
      simp only [Image.apply, Linear.plus, Linear.smul]
      have ey (a : Fin n) :
          L.y.map (fun b => x a * y b * L.z.map z k) j =
            (x a * L.z.map z k) * L.y.map y j := by
        have h' : (fun b => x a * y b * L.z.map z k) =
            fun b => (x a * L.z.map z k) * y b := by
          funext b; rw [Rat.mul_assoc, Rat.mul_comm (y b), Rat.mul_assoc]
        rw [h', L.y.smul]
      have ex : (fun a => x a * L.z.map z k * L.y.map y j) =
          fun a => (L.y.map y j * L.z.map z k) * x a := by
        funext a; rw [Rat.mul_assoc, Rat.mul_comm (L.z.map z k), Rat.mul_comm (x a)]
      simp only [ey, ex, Linear.smul]
      rw [Rat.mul_comm _ (L.x.map x i), Rat.mul_assoc]
    rw [he]; exact HasCP.cons _ _ _ ih

theorem Image.rank_le {n m : Nat} (L : Image n m) (A : Cube n) :
    rank (L.apply A) ≤ rank A :=
  (rank_spec _).2 _ (L.cp (rank_spec A).1)

structure Base where
  d : Nat
  two : 2 ≤ d
  S : Cube d

def Base.hi (B : Base) {m : Nat} (i : Fin (B.d^(m+1))) : Fin (B.d^m) :=
  ⟨i.val / B.d, (Nat.div_lt_iff_lt_mul (Nat.lt_of_lt_of_le (by decide) B.two)).2
    (by rw [← Nat.pow_succ]; exact i.isLt)⟩

def Base.lo (B : Base) {m : Nat} (i : Fin (B.d^(m+1))) : Fin B.d :=
  ⟨i.val % B.d, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) B.two)⟩

/-- The m-th Kronecker power. Each leg is split into the last digit
and the preceding m digits in base d in the successor clause. -/
def Base.power (B : Base) : (m : Nat) → Cube (B.d^m)
  | 0 => fun _ _ _ => 1
  | m+1 => fun i j k =>
      B.power m (B.hi (m:=m) i) (B.hi (m:=m) j) (B.hi (m:=m) k) *
      B.S (B.lo (m:=m) i) (B.lo (m:=m) j) (B.lo (m:=m) k)

abbrev Catalogue := Nat → Base

structure Block (C : Catalogue) (N : Nat) where
  idx : Nat
  copies : Nat
  L : Image ((C idx).d ^ copies) N

variable {C : Catalogue} {N : Nat}

def Block.width (b : Block C N) : Nat := (C b.idx).d ^ b.copies
def Block.source (b : Block C N) : Cube b.width := (C b.idx).power b.copies
noncomputable def Block.charge (b : Block C N) : Nat := rank b.source
def Block.square (b : Block C N) : Nat := b.width * b.width

theorem Block.width_pos (b : Block C N) : 0 < b.width :=
  Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) (C b.idx).two)

theorem Block.charge_le (b : Block C N) : b.charge ≤ b.square :=
  rank_le_square _

def assemble : List (Block C N) → Cube N
  | [] => fun _ _ _ => 0
  | b::bs => fun i j k => b.L.apply b.source i j k + assemble bs i j k

def mass {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + mass f xs

theorem rank_assemble (bs : List (Block C N)) :
    rank (assemble bs) ≤ mass Block.charge bs := by
  induction bs with
  | nil => exact (rank_spec _).2 _ HasCP.nil
  | cons b bs ih =>
    exact Nat.le_trans (rank_add _ _) (Nat.add_le_add (b.L.rank_le b.source) ih)

theorem mass_bound {α : Type} {xs : List α} (f g : α → Nat) (u v : Nat)
    (h : ∀ x ∈ xs, u * f x ≤ v * g x) :
    u * mass f xs ≤ v * mass g xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, Nat.mul_add]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem each_le_mass {α : Type} (f : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) :
    f x ≤ mass f xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [mass]
    rcases List.mem_cons.mp h with e | e
    · subst a; omega
    · have := ih e; omega

theorem mass_strict {α : Type} {xs : List α} (f g : α → Nat) (u v : Nat)
    (hne : xs ≠ []) (h : ∀ x ∈ xs, u * f x < v * g x) :
    u * mass f xs < v * mass g xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [mass, Nat.mul_add]
    exact Nat.add_lt_add_of_lt_of_le (h x (by simp))
      (mass_bound f g u v fun y hy => Nat.le_of_lt (h y (by simp [hy])))

/-- Only external asymptotic input for the upper-bound results.
For each fixed base, eventually R^2 ≤ side^3. This is weaker than
(2.1) since 10161 / 8503 < 3/2. No uniform threshold is imposed. -/
def FixedPowerBound (C : Catalogue) : Prop :=
  ∀ i, ∃ m₀, ∀ m ≥ m₀,
    let s := (C i).d ^ m
    let r := rank ((C i).power m)
    r * r ≤ s * (s * s)

theorem ratio_of_three_halves {r s D : Nat} (h : r*r ≤ s*(s*s))
    (hd : D*D ≤ s) : D*r ≤ s*s := by
  have h₂ : (D*r)*(D*r) ≤ (s*s)*(s*s) := by
    calc
      _ = (D*D)*(r*r) := by ac_rfl
      _ ≤ s*(s*(s*s)) := Nat.mul_le_mul hd h
      _ = _ := by ac_rfl
  exact Nat.le_of_not_lt fun hn =>
    Nat.not_lt_of_ge h₂ (Nat.mul_lt_mul_of_lt_of_lt hn hn)

theorem uniform_power_bound (base : FixedPowerBound C) (I D : Nat) :
    ∃ A, ∀ {N : Nat} (b : Block C N), b.idx ≤ I → A < b.width →
       D * b.charge ≤ b.square := by
  have one (i : Nat) :
      ∃ A, ∀ {N : Nat} (b : Block C N), b.idx = i → A < b.width →
        D * b.charge ≤ b.square := by
    obtain ⟨m₀, h⟩ := base i
    refine ⟨(C i).d ^ m₀ + D * D, ?_⟩
    intro n b hi hb
    subst i
    have hm : m₀ ≤ b.copies := by
      apply Nat.le_of_not_lt
      intro hh
      have := Nat.pow_le_pow_right
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) (C b.idx).two) (Nat.le_of_lt hh)
      unfold Block.width at hb; omega
    apply ratio_of_three_halves (s:=b.width) (r:=b.charge) (h b.copies hm)
    omega
  induction I with
  | zero =>
    obtain ⟨A, h⟩ := one 0
    exact ⟨A, fun b hi => h b (by omega)⟩
  | succ i ih =>
    obtain ⟨A, h⟩ := one (i+1)
    obtain ⟨B, g⟩ := ih
    refine ⟨A+B, ?_⟩
    intro n b hi hb
    by_cases e : b.idx = i+1
    · exact h b e (by omega)
    · exact g b (by omega) (by omega)

def Block.tail (I : Nat) (b : Block C N) := if b.idx > I then b.square else 0
def Block.small (A : Nat) (b : Block C N) := if b.width ≤ A then b.square else 0

/-- Reciprocal epsilon definition of f(n) = o(side(n)^2), with a weak
inequality so that integer comparisons suffice. -/
def Subquadratic (side f : Nat → Nat) : Prop :=
  ∀ t, ∃ n₀, ∀ n ≥ n₀, t * f n ≤ side n * side n

def Tight (side : Nat → Nat) (bs : ∀ n, List (Block C (side n))) : Prop :=
  ∀ t, ∃ I n₀, ∀ n ≥ n₀,
    t * mass (Block.tail I) (bs n) ≤ side n * side n

theorem split_mass {I A D : Nat} (bs : List (Block C N))
    (h : ∀ b : Block C N, b.idx ≤ I → A < b.width → D*b.charge ≤ b.square) :
    D * mass Block.charge bs ≤ mass Block.square bs +
      D * mass (Block.tail I) bs + D * mass (Block.small A) bs := by
  induction bs with
  | nil => simp [mass]
  | cons b bs ih =>
    have h₁ : D*b.charge ≤ b.square + D*b.tail I + D*b.small A := by
      unfold Block.tail Block.small
      have hu := Nat.mul_le_mul_left D b.charge_le
      by_cases hi : b.idx > I
      · rw [if_pos hi]; omega
      by_cases hs : b.width ≤ A
      · rw [if_pos hs]; omega
      have := h b (by omega) (by omega); omega
    simp only [mass, Nat.mul_add]; omega

/-- The first assertion of Theorem 2.2, with a free choice of index scale,
so that in particular side(n) can be 2^n. -/
theorem power_block_obstruction (base : FixedPowerBound C)
    {side : Nat → Nat} (bs : ∀ n, List (Block C (side n)))
    (sumBound : ∃ K n₀, ∀ n ≥ n₀,
       mass Block.square (bs n) ≤ K * (side n * side n))
    (tight : Tight side bs)
    (bounded : ∀ A, Subquadratic side (fun n => mass (Block.small A) (bs n))) :
    Subquadratic side (fun n => rank (assemble (bs n))) := by
  intro t
  obtain ⟨k, n₁, h₁⟩ := sumBound
  let K := k+1
  let D := K*(3*t)
  obtain ⟨I, n₂, h₂⟩ := tight (3*t)
  obtain ⟨A, hA⟩ := uniform_power_bound base I D
  obtain ⟨n₃, h₃⟩ := bounded A (3*t)
  refine ⟨n₁+n₂+n₃, ?_⟩
  intro n hn
  have u : D * mass (Block.tail I) (bs n) ≤ K * (side n * side n) := by
    rw [show D = K*(3*t) from rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (h₂ n (by omega))
  have v : D * mass (Block.small A) (bs n) ≤ K * (side n * side n) := by
    rw [show D = K*(3*t) from rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (h₃ n (by omega))
  have w := Nat.le_trans (h₁ n (by omega)) (Nat.mul_le_mul_right
    (side n * side n) (show k ≤ K by exact Nat.le_succ k))
  have ha := Nat.le_trans (Nat.mul_le_mul_left D (rank_assemble (bs n)))
      (split_mass (bs n) (I:=I) (A:=A) hA)
  apply Nat.le_of_mul_le_mul_left (c:=3*K) _ (by exact Nat.mul_pos (by decide) (Nat.succ_pos _))
  rw [show 3*K*(t*rank (assemble (bs n))) = D * rank (assemble (bs n)) by
    unfold D; ac_rfl, Nat.mul_assoc 3 K]
  omega

/-- For sorted catalogue indices i>J the capacities N/2^i sum to at most
N/2^J. Omitted and empty slots require no separate case. -/
theorem dyadic_volume {J : Nat} (bs : List (Block C N))
    (ordered : bs.Pairwise fun x y => x.idx < y.idx)
    (start : ∀ b ∈ bs, J < b.idx)
    (slot : ∀ b ∈ bs, 2^b.idx * b.width ≤ N) :
    2^J * mass Block.width bs ≤ N := by
  induction bs generalizing J with
  | nil => simp [mass]
  | cons b bs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ordered
    have hx := ih rest first (fun a ha => slot a (by simp [ha]))
    have hy := slot b (by simp)
    have hp := Nat.pow_le_pow_right (n:=2) (by decide)
      (show J+1 ≤ b.idx from start b (by simp))
    rw [Nat.pow_succ] at hp
    have hu := Nat.le_trans (Nat.mul_le_mul_right b.width hp) hy
    have hv := Nat.le_trans (Nat.mul_le_mul_right (mass Block.width bs) hp) hx
    rw [Nat.mul_right_comm] at hu hv
    rw [mass, Nat.mul_add]; omega

theorem power_mass_le (bs : List (Block C N)) (cap : mass Block.width bs ≤ N) :
    mass Block.square bs ≤ N*N := by
  have h := mass_bound (xs:=bs) Block.square Block.width 1 N (by
    intro x hx
    rw [Nat.one_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (each_le_mass _ hx) cap))
  rw [Nat.one_mul] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ cap)

/-- Upper-bound half of Corollary 2.3, with any local maps, any omitted
indices, and any powers fitting their allotted slots. -/
theorem dyadic_subquadratic (base : FixedPowerBound C)
    (bs : ∀ n, List (Block C (2^n)))
    (ordered : ∀ n, (bs n).Pairwise fun x y => x.idx < y.idx)
    (start : ∀ n b, b ∈ bs n → 0 < b.idx)
    (slot : ∀ n b, b ∈ bs n → 2^b.idx * b.width ≤ 2^n) :
    Subquadratic (fun n => 2^n) (fun n => rank (assemble (bs n))) := by
  have cap (n : Nat) : mass Block.width (bs n) ≤ 2^n := by
    simpa using dyadic_volume (bs n) (ordered n) (start n) (slot n)
  refine power_block_obstruction base (side:=fun n => 2^n) bs ?_ ?_ ?_
  · exact ⟨1,0, fun n _ => by simpa using power_mass_le (bs n) (cap n)⟩
  · intro t
    refine ⟨t,0, ?_⟩
    intro n _
    refine Nat.le_trans (mass_bound (xs:=bs n) (Block.tail t) Block.width t (2^n) ?_)
        (Nat.mul_le_mul_left _ (cap n))
    intro b hb
    unfold Block.tail
    split
    · rename_i hi
      have hi' : t ≤ 2^b.idx := Nat.le_trans (Nat.le_of_lt hi)
        (Nat.le_of_lt Nat.lt_two_pow_self)
      unfold Block.square; rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ hi') (slot n b hb))
    · simp
  · intro A t
    refine ⟨t*A, ?_⟩
    intro n hn
    refine Nat.le_trans (mass_bound (xs:=bs n) (Block.small A) Block.width t (2^n) ?_)
        (Nat.mul_le_mul_left _ (cap n))
    intro b _
    unfold Block.small
    split
    · rename_i hi
      unfold Block.square; rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left t hi)
        (Nat.le_trans hn (Nat.le_of_lt Nat.lt_two_pow_self)))
    · simp

/-- Simultaneous large side and large rank density. The two coefficients
of Theorem 2.2 are c = p/q and C = u/v, so the condition uses no rounding. -/
def Witness (p q u v N : Nat) {C : Catalogue} (b : Block C N) : Prop :=
  p*v*N ≤ 2*q*u*b.width ∧ p*v*v*b.square ≤ 2*q*u*u*b.charge

theorem witness_of_quadratic {p q u v : Nat} (bs : List (Block C N))
    (hp : p > 0) (hn : N > 0)
    (volume : v * mass Block.width bs ≤ u * N)
    (hard : p*(N*N) ≤ q * rank (assemble bs)) :
    ∃ b ∈ bs, Witness p q u v N b := by
  have hle := Nat.le_trans hard (Nat.mul_le_mul_left q (rank_assemble bs))
  have hne : bs ≠ [] := by
    intro e; rw [e, mass, Nat.mul_zero] at hle
    exact (Nat.not_le_of_lt (Nat.mul_pos hp (Nat.mul_pos hn hn))) hle
  apply Classical.byContradiction
  intro nope
  have term : ∀ b ∈ bs, 2*q*u*b.charge < p*v*N*b.width := by
    intro b hb
    by_cases e : p*v*N ≤ 2*q*u*b.width
    · have h : 2*q*u*u*b.charge < p*v*v*b.square := Nat.lt_of_not_ge
        (fun f => nope ⟨b, hb, e, f⟩)
      have w := Nat.le_trans (Nat.mul_le_mul_left v (each_le_mass Block.width hb)) volume
      apply Nat.lt_of_mul_lt_mul_left (a:=u)
      calc
        u * (2*q*u*b.charge) = 2*q*u*u*b.charge := by ac_rfl
        _ < p*v*v*b.square := h
        _ = p*v*b.width * (v*b.width) := by unfold Block.square; ac_rfl
        _ ≤ p*v*b.width * (u*N) := Nat.mul_le_mul_left _ w
        _ = u * (p*v*N*b.width) := by ac_rfl
    · have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge e) b.width_pos
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ b.charge_le)
        (by unfold Block.square; rw [← Nat.mul_assoc]; exact h)
  have htotal := mass_strict Block.charge Block.width (2*q*u) (p*v*N) hne term
  have hcontra : p*v*N*mass Block.width bs ≤ 2*q*u*mass Block.charge bs := by
    calc
      _ = p*N*(v*mass Block.width bs) := by ac_rfl
      _ ≤ p*N*(u*N) := Nat.mul_le_mul_left _ volume
      _ = u*(p*(N*N)) := by ac_rfl
      _ ≤ u*(q*mass Block.charge bs) := Nat.mul_le_mul_left _ hle
      _ = q*u*mass Block.charge bs := by ac_rfl
      _ ≤ 2*q*u*mass Block.charge bs := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        omega
  exact Nat.not_le_of_lt htotal hcontra

/-- Every macroscopic witness leaves any fixed catalogue prefix, uniformly
in the number of blocks and in the local linear maps. -/
theorem witness_escape (base : FixedPowerBound C)
    {p q u v : Nat} (hp : p > 0) (hv : v > 0) (I : Nat) :
    ∃ N₀, ∀ N ≥ N₀, ∀ b : Block C N, Witness p q u v N b → I < b.idx := by
  obtain ⟨A, hA⟩ := uniform_power_bound base I (2*q*u*u+1)
  refine ⟨2*q*u*A+1, ?_⟩
  intro M hM b hw
  apply Nat.lt_of_not_ge
  intro hi
  have hs : A < b.width := by
    have hm : M ≤ p*v*M := by
      simpa using Nat.mul_le_mul_right M (show 1 ≤ p*v from Nat.mul_pos hp hv)
    apply Nat.lt_of_not_ge
    intro ha
    have := Nat.le_trans (Nat.le_trans hm hw.1) (Nat.mul_le_mul_left (2*q*u) ha)
    omega
  have eu := hA b hi hs
  have hl : b.square ≤ 2*q*u*u*b.charge := by
    have h' : 1*b.square ≤ p*v*v*b.square :=
      Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hp hv) hv)
    exact Nat.le_trans (by simpa using h') hw.2
  have hpos : 0 < b.square := Nat.mul_pos b.width_pos b.width_pos
  rw [Nat.add_mul, Nat.one_mul] at eu
  have hz : b.charge = 0 := by omega
  rw [hz, Nat.mul_zero] at hl
  omega

/-- Multiplying two pure tensors after any alignment of their indices. -/
theorem cp_pure_product {d e r : Nat} {B : Cube d} (hB : HasCP B r)
    (g : Fin e → Fin d) (u v w : Fin e → Rat) :
    HasCP (fun i j k => (u i * v j * w k) * B (g i) (g j) (g k)) r := by
  induction hB with
  | nil => simp only [Rat.mul_zero]; exact HasCP.nil
  | @cons T t x y z _ ih =>
    have arith (a b c d f h : Rat) :
        a*b*c*(d*f*h) = (a*d)*(b*f)*(c*h) := by
      have hl (a b c : Rat) : a * (b * c) = b * (a * c) := by
        rw [← Rat.mul_assoc, Rat.mul_comm a, Rat.mul_assoc]
      simp only [hl, Rat.mul_comm]
    simp only [Rat.mul_add, arith]
    exact HasCP.cons (fun i => u i * x (g i)) (fun i => v i * y (g i))
      (fun i => w i * z (g i)) ih

theorem cp_product {m n r s : Nat} {A : Cube m} {B : Cube n}
    (hA : HasCP A r) (hB : HasCP B s) (f : Fin N → Fin m) (g : Fin N → Fin n) :
    HasCP (fun i j k => A (f i) (f j) (f k) * B (g i) (g j) (g k)) (r*s) := by
  induction hA with
  | nil => simp only [Rat.zero_mul, Nat.zero_mul]; exact HasCP.nil
  | @cons T t x y z _ ih =>
    simp only [Rat.add_mul, Nat.succ_mul, Nat.add_comm (t*s)]
    exact cp_add (cp_pure_product hB g (fun i => x (f i)) (fun i => y (f i))
      (fun i => z (f i))) ih

def Base.join (B : Base) {m : Nat} (a : Fin (B.d ^ m)) (b : Fin B.d) :
    Fin (B.d ^ (m+1)) :=
  ⟨b.val + a.val * B.d, by
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul_right B.d (show a.val+1 ≤ B.d^m from a.isLt)
    rw [Nat.succ_mul] at h
    omega⟩

theorem Base.hi_join (B : Base) {m : Nat} (a : Fin (B.d ^ m)) (b : Fin B.d) :
    B.hi (m:=m) (B.join (m:=m) a b) = a := by
  apply Fin.ext
  simp only [hi, join, Nat.add_mul_div_right _ _ (show B.d>0 by have := B.two; omega),
    Nat.div_eq_of_lt b.isLt, Nat.zero_add]

theorem Base.lo_join (B : Base) {m : Nat} (a : Fin (B.d ^ m)) (b : Fin B.d) :
    B.lo (m:=m) (B.join (m:=m) a b) = b := by
  apply Fin.ext
  simp only [lo, join, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

theorem Base.split_power (B : Base) (l t : Nat) :
    ∃ f : Fin (B.d^(l+t)) → Fin (B.d^l), ∃ g : Fin (B.d^(l+t)) → Fin (B.d^t),
      ∀ i j k, B.power (l+t) i j k =
        B.power l (f i) (f j) (f k) * B.power t (g i) (g j) (g k) := by
  induction t with
  | zero =>
    refine ⟨id, fun _ => ⟨0, by simp⟩, ?_⟩
    intro i j k; simp [power]
  | succ t ih =>
    obtain ⟨f,g,h⟩ := ih
    let a := B.hi (m:=l+t)
    let b := B.lo (m:=l+t)
    refine ⟨fun i => f (a i), fun i => B.join (m:=t) (g (a i)) (b i), ?_⟩
    intro i j k
    change B.power (l+t+1) i j k = _
    simp only [power, hi_join, lo_join, a, b, h, Rat.mul_assoc]

theorem Base.rank_mul (B : Base) (l t : Nat) :
    rank (B.power (l+t)) ≤ rank (B.power l) * rank (B.power t) := by
  obtain ⟨f,g,h⟩ := B.split_power l t
  apply (rank_spec _).2
  have he : B.power (l+t) = fun i j k =>
      B.power l (f i) (f j) (f k) * B.power t (g i) (g j) (g k) :=
    funext fun i => funext fun j => funext fun k => h i j k
  rw [he]
  exact cp_product (rank_spec _).1 (rank_spec _).1 f g

theorem Base.batch (B : Base) (l a t r : Nat) (h : rank (B.power l) ≤ r) :
    rank (B.power (l*a+t)) ≤ r^a * (B.d^t * B.d^t) := by
  induction a with
  | zero => rw [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul]; exact rank_le_square (B.power t)
  | succ a ih =>
    rw [Nat.mul_succ, Nat.add_comm (l*a) l, Nat.add_assoc, Nat.pow_succ,
      Nat.mul_comm (r^a) r, Nat.mul_assoc]
    exact Nat.le_trans (B.rank_mul _ _) (Nat.mul_le_mul h ih)

def Binary (T : Cube N) : Prop := ∀ i j k, T i j k = 0 ∨ T i j k = 1

/-- Equation (1.1) in the special case b = 0 and E = 0, with w = 2^q.
For q ≥ 1 this gives a coupled reading of budget exactly M. -/
def ExactReading (T : Cube N) (q M : Nat) : Prop :=
  0 < M ∧ ∃ Z : Cube N, HasCP Z M ∧
    (∀ i j k, ∃ z : Int, (z : Rat) = Z i j k) ∧
    (∀ i j k, ∃ g : Int, T i j k = Z i j k + 2^q * (g : Rat))

theorem cp_nonempty (T : Cube N) : HasCP T (max 1 (rank T)) := by
  by_cases hr : rank T = 0
  · rw [hr, show max 1 0 = 1 by decide]
    have h := (rank_spec T).1
    rw [hr] at h
    cases h
    simpa only [Rat.zero_mul] using cp_single (n:=N) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  · rw [Nat.max_eq_right (by omega)]
    exact (rank_spec _).1

theorem binary_exact (T : Cube N) (h : Binary T) (q : Nat) :
    ExactReading T q (max 1 (rank T)) := by
  refine ⟨by omega, T, cp_nonempty T, ?_, ?_⟩
  · intro i j k
    rcases h i j k with he | he
    · exact ⟨0, by rw [he]; decide⟩
    · exact ⟨1, by rw [he]; decide⟩
  · intro i j k
    exact ⟨0, by simp [Rat.add_zero, Rat.mul_zero]⟩

theorem rank_pos (T : Cube N) (h : T ≠ fun _ _ _ => 0) : 1 ≤ rank T := by
  apply Nat.le_of_not_lt
  intro he
  have hc := (rank_spec T).1
  rw [show rank T = 0 by omega] at hc
  cases hc
  exact h rfl

theorem binary_exact_rank (T : Cube N) (h : Binary T)
    (nz : T ≠ fun _ _ _ => 0) (q : Nat) : ExactReading T q (rank T) := by
  have he := binary_exact T h q
  rw [Nat.max_eq_right (rank_pos T nz)] at he
  exact he

/-- Uniformity in q. The same positive number of products works for every q.
The maximum with 1 handles the zero tensor under the convention M ≥ 1. -/
theorem subquadratic_reading (T : ∀ n : Nat, Cube (2^n))
    (binary : ∀ n, Binary (T n))
    (rankBound : Subquadratic (fun n => 2^n) (fun n => rank (T n))) :
    ∀ t, ∃ n₀, ∀ n ≥ n₀, ∃ M, t * M ≤ 2^n * 2^n ∧ ∀ q, ExactReading (T n) q M := by
  intro t
  obtain ⟨n₁,h₁⟩ := rankBound t
  refine ⟨n₁+t, ?_⟩
  intro n hn
  refine ⟨max 1 (rank (T n)), ?_, binary_exact _ (binary n)⟩
  by_cases hp : 1 ≤ rank (T n)
  · rw [Nat.max_eq_right hp]
    exact h₁ n (by omega)
  · rw [Nat.max_eq_left (by omega)]
    have : t ≤ 2^n := Nat.le_trans (show t ≤ n by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact Nat.mul_le_mul this (Nat.pow_pos (by decide))

theorem dyadic_exact_cost (base : FixedPowerBound C)
    (bs : ∀ n, List (Block C (2^n)))
    (ordered : ∀ n, (bs n).Pairwise fun x y => x.idx < y.idx)
    (start : ∀ n b, b ∈ bs n → 0 < b.idx)
    (slot : ∀ n b, b ∈ bs n → 2^b.idx * b.width ≤ 2^n)
    (binary : ∀ n, Binary (assemble (bs n))) :
    ∀ t, ∃ n₀, ∀ n ≥ n₀, ∃ M, t*M ≤ 2^n * 2^n ∧
      ∀ q, ExactReading (assemble (bs n)) q M :=
  subquadratic_reading _ binary (dyadic_subquadratic base bs ordered start slot)

/-- A finite certificate for the exponent u/v. In Theorem 2.4 take
u = 10161*j + 8503, v = 8503*j, D = 2^⌊√n⌋, j > 0. -/
def Certified (b : Block C N) (u v D : Nat) : Prop :=
  b.width ≤ N ∧ ∃ l r, 0 < l ∧ (C b.idx).d ^ l ≤ D ∧
    HasCP ((C b.idx).power l) r ∧ r^v ≤ ((C b.idx).d^l)^u

theorem certified_charge {u v D : Nat} (b : Block C N)
    (h : Certified b u v D) :
    b.charge^v ≤ N^u * (D*D)^v := by
  obtain ⟨hN, l, r, hl, hd, hc, hr⟩ := h
  let B := C b.idx
  let a := b.copies / l
  let t := b.copies % l
  have ht : t < l := Nat.mod_lt _ hl
  have hdt : B.d^t ≤ D := Nat.le_trans
    (Nat.pow_le_pow_right (show B.d > 0 by have := B.two; omega) (Nat.le_of_lt ht)) hd
  have he : l*a+t = b.copies := Nat.div_add_mod _ _
  have hlp : (B.d^l)^a ≤ N := by
    rw [← Nat.pow_mul]
    refine Nat.le_trans (Nat.pow_le_pow_right
      (show B.d > 0 by have := B.two; omega) (show l*a ≤ b.copies by omega)) hN
  have hb := B.batch l a t r ((rank_spec _).2 _ hc)
  rw [he] at hb
  calc
    _ ≤ (r^a * (B.d^t * B.d^t))^v := Nat.pow_le_pow_left hb _
    _ = (r^v)^a * (B.d^t * B.d^t)^v := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a v, Nat.pow_mul]
    _ ≤ ((B.d^l)^u)^a * (D*D)^v := Nat.mul_le_mul (Nat.pow_le_pow_left hr _)
      (Nat.pow_le_pow_left (Nat.mul_le_mul hdt hdt) _)
    _ = ((B.d^l)^a)^u * (D*D)^v := by
      rw [← Nat.pow_mul (B.d^l), Nat.mul_comm u a, Nat.pow_mul]
    _ ≤ N^u * (D*D)^v := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlp _)

theorem mass_power {α : Type} (xs : List α) (f : α → Nat) {v A : Nat} (hv : 0 < v)
    (h : ∀ x ∈ xs, f x ^ v ≤ A) : mass f xs ^ v ≤ xs.length^v * A := by
  have aux : ∃ m, mass f xs ≤ xs.length*m ∧ m^v ≤ A := by
    induction xs with
    | nil => exact ⟨0, by simp [mass], by simp [Nat.zero_pow hv]⟩
    | cons x xs ih =>
      obtain ⟨m,hm,hp⟩ := ih (fun y hy => h y (by simp [hy]))
      refine ⟨max (f x) m, ?_, ?_⟩
      · rw [mass, List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add (Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))
          (Nat.le_max_left _ _)
      · by_cases he : f x ≤ m
        · rw [Nat.max_eq_right he]; exact hp
        · rw [Nat.max_eq_left (by omega)]; exact h x (by simp)
  obtain ⟨m,hm,hp⟩ := aux
  refine Nat.le_trans (Nat.pow_le_pow_left hm _) ?_
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ hp

/-- The finite rank estimate in Theorem 2.4, with the rational exponent
cleared by taking the v-th power. No hypothesis on asymptotic rank. -/
theorem controlled_catalogue {u v D n : Nat} (bs : List (Block C N)) (hv : 0 < v)
    (count : bs.length ≤ n) (cert : ∀ b ∈ bs, Certified b u v D) :
    rank (assemble bs)^v ≤ n^v * (N^u * (D*D)^v) := by
  exact Nat.le_trans (Nat.pow_le_pow_left (rank_assemble bs) _)
    (Nat.le_trans (mass_power bs Block.charge hv (fun b hb => certified_charge b (cert b hb)))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left count _)))

end TensorLimits.Blocks
