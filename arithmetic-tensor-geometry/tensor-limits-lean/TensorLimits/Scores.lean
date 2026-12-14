import Std

/-!
The weighted expansion tree calculation in Theorem 12.4.
At height zero one may select 1 or E₀. At positive height one may
select the linear form at that height, or expand the two copies of the
previous square input independently.
-/

namespace TensorLimits.Scores

inductive Tree : Nat → Type where
  | one : Tree 0
  | term (i : Nat) : Tree i
  | split {s : Nat} : Tree s → Tree s → Tree (s+1)

namespace Tree
variable {s : Nat}

/-- Sum over selected linear forms, retaining multiplicities. -/
def total (g : Nat → Nat) : {s : Nat} → Tree s → Nat
  | _, .one => 0
  | _, .term i => g i
  | _, .split p q => p.total g + q.total g

def size (t : Tree s) := t.total (fun _ => 1)
def score (t : Tree s) := t.total (fun i => i)
def mass (t : Tree s) := t.total (fun i => 2^i)
def count (t : Tree s) (i : Nat) := t.total (fun j => if j = i then 1 else 0)

def adjacent (u : Nat) : {s : Nat} → Tree s → Prop
  | _, .one => True
  | _, .term i => i = u ∨ i = u+1
  | _, .split p q => p.adjacent u ∧ q.adjacent u

theorem size_split (p q : Tree s) : (split p q).size = p.size + q.size := rfl
theorem score_split (p q : Tree s) : (split p q).score = p.score + q.score := rfl
theorem mass_split (p q : Tree s) : (split p q).mass = p.mass + q.mass := rfl
theorem count_split (p q : Tree s) (i : Nat) :
    (split p q).count i = p.count i + q.count i := rfl

theorem kraft (t : Tree s) : t.mass ≤ 2^s := by
  induction t with
  | one => decide
  | term i => exact Nat.le_refl _
  | @split s p q ih jh => rw [mass_split,Nat.pow_succ]; omega

theorem size_le_mass (t : Tree s) : t.size ≤ t.mass := by
  induction t with
  | one => decide
  | term i => exact Nat.two_pow_pos i
  | split p q ih jh => exact Nat.add_le_add ih jh

theorem empty_score (t : Tree s) (h : t.size = 0) : t.score = 0 := by
  induction t with
  | one => rfl
  | term i => contradiction
  | split p q ih jh => rw [size_split] at h; rw [score_split,ih (by omega),jh (by omega)]

private theorem line (d : Nat) :
    d+1 ≤ 2^d ∧ (d+1 = 2^d ↔ d = 0 ∨ d = 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    by_cases h : d = 0
    · subst d; decide
    omega

/-- Supporting line inequality, with denominators cleared. -/
theorem tangent (i u : Nat) :
    2^u * (i+1) ≤ 2^u * u + 2^i ∧
    (2^u * (i+1) = 2^u * u + 2^i ↔ i = u ∨ i = u+1) := by
  by_cases h : i < u
  · have := Nat.mul_le_mul_left (2^u) (show i+1 ≤ u by omega)
    have := Nat.two_pow_pos i
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show u ≤ i by omega)
  rw [Nat.add_assoc, Nat.mul_add, Nat.pow_add]
  obtain ⟨hl,he⟩ := line d
  have hl' := Nat.mul_le_mul_left (2^u) hl
  have he' := Nat.mul_right_inj (Nat.ne_of_gt (Nat.two_pow_pos u)) (b := d+1) (c := 2^d)
  omega

theorem tangent_sum (t : Tree s) (u : Nat) :
    2^u * (t.score + t.size) ≤ 2^u * u * t.size + t.mass ∧
    (2^u * (t.score + t.size) = 2^u * u * t.size + t.mass ↔ t.adjacent u) := by
  induction t with
  | one => simp [score,size,mass,total,adjacent]
  | term i => simpa only [score,size,mass,total,adjacent,Nat.mul_one] using tangent i u
  | split p q ih jh =>
    rw [size_split,score_split,mass_split,adjacent,← ih.2,← jh.2]
    simp only [Nat.mul_add] at *
    omega

theorem counts (t : Tree s) (u : Nat) (h : t.adjacent u) :
    t.size = t.count u + t.count (u+1) ∧
    t.mass = 2^u * (t.size + t.count (u+1)) := by
  induction t with
  | one => simp [size,count,mass,total]
  | term i =>
    rcases h with h|h <;> subst i <;> simp [size,count,mass,total,Nat.pow_succ]
  | split p q ih jh =>
    obtain ⟨ha,hb⟩ := ih h.1
    obtain ⟨hc,hd⟩ := jh h.2
    rw [size_split,mass_split,count_split,count_split,hb,hd]
    simp only [Nat.mul_add]
    omega
end Tree

/-- Every cardinality in the stated range is attained by a full tree
with all its selected heights in the two consecutive levels u and u+1. -/
theorem balanced (u f l : Nat) (hl : 2^f ≤ 2*l) (hu : l ≤ 2^f) :
    ∃ t : Tree (u+f), t.size = l ∧ t.adjacent u ∧ t.mass = 2^(u+f) := by
  induction f generalizing l with
  | zero =>
    have h : l = 1 := by simp at hl hu; omega
    subst l
    exact ⟨.term u,rfl,Or.inl rfl,rfl⟩
  | succ f ih =>
    rw [Nat.pow_succ] at hl hu
    by_cases he : l = 1
    · have hf : f = 0 := by
        have hh : 2^f ≤ 2^0 := by omega
        have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
        omega
      subst l f
      exact ⟨.term (u+1),rfl,Or.inr rfl,rfl⟩
    have hp := Nat.two_pow_pos f
    have heven : 2^f ≤ 2*(l/2) := by
      cases f with
      | zero => omega
      | succ f => rw [Nat.pow_succ] at hl ⊢; omega
    obtain ⟨p,hp₁,hp₂,hp₃⟩ := ih (l/2) heven (by omega)
    obtain ⟨q,hq₁,hq₂,hq₃⟩ := ih (l-l/2) (by omega) (by omega)
    refine ⟨.split p q,?_,⟨hp₂,hq₂⟩,?_⟩
    · rw [Tree.size_split,hp₁,hq₁]; omega
    · rw [Tree.mass_split,hp₃,hq₃,← Nat.add_assoc,Nat.pow_succ]; omega

theorem score_bound (u f : Nat) (t : Tree (u+f)) :
    t.score + t.size ≤ u*t.size + 2^f ∧
    (t.score + t.size = u*t.size + 2^f ↔ t.adjacent u ∧ t.mass = 2^(u+f)) := by
  have hk := t.kraft
  have ht := t.tangent_sum u
  have hrewrite : 2^u * (u*t.size + 2^f) = 2^u*u*t.size + 2^(u+f) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_add]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos u)
    rw [hrewrite]
    omega
  · rw [← Nat.mul_right_inj (Nat.ne_of_gt (Nat.two_pow_pos u)),hrewrite,← ht.2]
    omega

theorem exact_counts (u f : Nat) (t : Tree (u+f))
    (h : t.score + t.size = u*t.size + 2^f) :
    t.count u = 2*t.size - 2^f ∧ t.count (u+1) = 2^f - t.size := by
  obtain ⟨ha,hm⟩ := (score_bound u f t).2.mp h
  obtain ⟨hc,hd⟩ := t.counts u ha
  rw [hm,Nat.pow_add,Nat.mul_right_inj (Nat.ne_of_gt (Nat.two_pow_pos u))] at hd
  omega

/-- The largest integer occurring in the score formula's exponent. -/
def ceilLog (l : Nat) : Nat := (2*l-1).log2

theorem ceilLog_bounds {l : Nat} (h : 0 < l) :
    2^ceilLog l < 2*l ∧ l ≤ 2^ceilLog l := by
  have h₁ := Nat.log2_self_le (show 2*l-1 ≠ 0 by omega)
  have h₂ := Nat.lt_log2_self (n := 2*l-1)
  rw [Nat.pow_succ] at h₂
  unfold ceilLog
  omega

theorem ceilLog_le {l s : Nat} (h : 0 < l) (hs : l ≤ 2^s) : ceilLog l ≤ s := by
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (show 2*l-1 ≠ 0 by omega)).mpr
  rw [Nat.pow_succ]
  omega

/-- A(s,l) in the paper. -/
def optimum (s l : Nat) : Nat :=
  if l = 0 then 0 else (s-ceilLog l)*l + 2^ceilLog l - l

theorem maximum_score {s l : Nat} (hl : 0 < l) (hs : l ≤ 2^s) :
    (∃ t : Tree s, t.size = l ∧ t.score = optimum s l) ∧
    ∀ t : Tree s, t.size = l →
      t.score ≤ optimum s l ∧
      (t.score = optimum s l ↔ t.adjacent (s-ceilLog l) ∧ t.mass = 2^s) ∧
      (t.score = optimum s l →
        t.count (s-ceilLog l) = 2*l - 2^ceilLog l ∧
        t.count (s-ceilLog l + 1) = 2^ceilLog l - l) := by
  have hf := ceilLog_le hl hs
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hf
  rw [Nat.add_comm] at hu
  subst s
  obtain ⟨hb,hc⟩ := ceilLog_bounds hl
  rw [optimum,if_neg (by omega),Nat.add_sub_cancel]
  constructor
  · obtain ⟨t,ht,ha,hm⟩ := balanced u (ceilLog l) l (Nat.le_of_lt hb) hc
    have he := (score_bound u (ceilLog l) t).2.mpr ⟨ha,hm⟩
    exact ⟨t,ht,by rw [ht] at he; omega⟩
  · intro t ht
    have h := score_bound u (ceilLog l) t
    have hc' := exact_counts u (ceilLog l) t
    rw [ht] at h hc'
    rw [← h.2]
    exact ⟨by omega,by omega,fun he => hc' (by omega)⟩

def empty : (s : Nat) → Tree s
  | 0 => .one
  | s+1 => .split (empty s) (empty s)

theorem empty_attains (s : Nat) :
    (empty s).size = 0 ∧ (empty s).score = optimum s 0 := by
  have h : (empty s).size = 0 := by
    induction s with
    | zero => rfl
    | succ s ih => rw [empty,Tree.size_split,ih]
  exact ⟨h, by rw [Tree.empty_score _ h]; simp [optimum]⟩

theorem ceilLog_mono {l k : Nat} (hl : 0 < l) (hk : l ≤ k) :
    ceilLog l ≤ ceilLog k :=
  ceilLog_le hl (Nat.le_trans hk (ceilLog_bounds (by omega : 0 < k)).2)

theorem ceilLog_step {l : Nat} (hl : 0 < l) :
    ceilLog (l+1) = ceilLog l ∨ (l = 2^ceilLog l ∧ ceilLog (l+1) = ceilLog l + 1) := by
  have h₁ := ceilLog_mono hl (show l ≤ l+1 by omega)
  have h₂ := (ceilLog_bounds hl).2
  by_cases h : l+1 ≤ 2^ceilLog l
  · have := ceilLog_le (by omega : 0 < l+1) h
    omega
  have he : l = 2^ceilLog l := by omega
  have h₃ := ceilLog_le (by omega : 0 < l+1)
    (show l+1 ≤ 2^(ceilLog l + 1) by rw [Nat.pow_succ]; omega)
  have h₄ := (ceilLog_bounds (by omega : 0 < l+1)).2
  right
  refine ⟨he,?_⟩
  by_cases hh : ceilLog (l+1) = ceilLog l
  · rw [hh] at h₄; omega
  omega

theorem optimum_add {s l : Nat} (hl : 0 < l) :
    optimum s l + l = (s-ceilLog l)*l + 2^ceilLog l := by
  have := (ceilLog_bounds hl).2
  rw [optimum,if_neg (by omega)]
  omega

/-- The interval hypothesis is explicit. The score can decrease on adding
a leaf when the positive slack of at least one level is dropped. -/
theorem increment {s l : Nat} (h : ceilLog (l+1)+1 ≤ s) :
    optimum s (l+1) = optimum s l + (if l = 0 then s else s - ceilLog (l+1) - 1) := by
  by_cases hl : l = 0
  · subst l
    have he : ceilLog (0+1) = 0 := by decide
    simp [optimum,he]
  rw [if_neg hl]
  have h₁ := optimum_add (s := s) (show 0 < l by omega)
  have h₂ := optimum_add (s := s) (show 0 < l+1 by omega)
  rw [Nat.mul_succ] at h₂
  rcases ceilLog_step (by omega : 0 < l) with hh|⟨ha,hb⟩
  · rw [hh] at h h₂ ⊢
    omega
  · have hc : s-ceilLog l = (s-ceilLog (l+1))+1 := by omega
    rw [hc,Nat.succ_mul] at h₁
    rw [show 2^ceilLog (l+1) = 2^ceilLog l * 2 by rw [hb,Nat.pow_succ]] at h₂
    omega

theorem increment_bound {s l q J : Nat} (hl : l < q) (hs : ceilLog q+1 ≤ s) (hJ : s ≤ J) :
    optimum s l ≤ optimum s (l+1) ∧ optimum s (l+1) ≤ optimum s l + J := by
  have := ceilLog_mono (show 0 < l+1 by omega) (show l+1 ≤ q by omega)
  rw [increment (by omega)]
  split <;> omega

/-- At fixed nonempty tag size, the exceptional coefficient levels
used by the channels with gap two are disjoint. -/
theorem disjoint_channels {i j l q : Nat} (hi : i < j) (hl : 0 < l) (hq : l ≤ q) :
    (ceilLog q + 1 + 2*i - ceilLog l) + 1 < ceilLog q + 1 + 2*j - ceilLog l := by
  have := ceilLog_mono hl hq
  omega

/-- For a cyclic sequence of tag sizes, the score of the next group can
increase by at most J. This includes the step q to zero. -/
theorem next_score {s t q J : Nat} (hs : ceilLog q+1 ≤ s) (hJ : s ≤ J) :
    optimum s ((t+1) % (q+1)) ≤ optimum s (t % (q+1)) + J := by
  have hm := Nat.mod_lt t (show 0 < q+1 by omega)
  rw [← Nat.mod_add_mod t (q+1) 1]
  by_cases h : t % (q+1) < q
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact (increment_bound h hs hJ).2
  · rw [show t % (q+1) + 1 = q+1 by omega,Nat.mod_self]
    simp [optimum]

/-- Position a_{j,t} of a coefficient block, with s the channel height. -/
def position (s q H P J t : Nat) : Nat :=
  (J*H + P)*t - H*optimum s (t % (q+1))

theorem score_growth {s q J : Nat} (hs : ceilLog q+1 ≤ s) (hJ : s ≤ J) (t : Nat) :
    optimum s (t % (q+1)) ≤ J*t := by
  induction t with
  | zero => simp [optimum]
  | succ t ih =>
    have := next_score (t := t) hs hJ
    rw [Nat.mul_succ]
    omega

theorem position_exact {s q J : Nat} (hs : ceilLog q+1 ≤ s) (hJ : s ≤ J) (t H P : Nat) :
    position s q H P J t + H*optimum s (t % (q+1)) = (J*H + P)*t := by
  have h := Nat.mul_le_mul_left H (score_growth hs hJ t)
  rw [← Nat.mul_assoc,Nat.mul_comm H J] at h
  unfold position
  rw [Nat.add_mul]
  omega

theorem spacing {s q J : Nat} (hs : ceilLog q+1 ≤ s) (hJ : s ≤ J) (t H P : Nat) :
    position s q H P J t + P ≤ position s q H P J (t+1) := by
  have h := Nat.mul_le_mul_left H (next_score (t := t) hs hJ)
  rw [Nat.mul_add,Nat.mul_comm H J] at h
  have h₁ := position_exact hs hJ t H P
  have h₂ := position_exact hs hJ (t+1) H P
  rw [Nat.mul_succ] at h₂
  omega

theorem endpoints (s q J H P B : Nat) (hb : 0 < B) :
    position s q H P J 0 = 0 ∧ position s q H P J (B-1) + P ≤ (J*H+P)*B := by
  have he : (J*H+P)*B = (J*H+P)*(B-1) + (J*H+P) := by
    rw [← Nat.mul_succ,show (B-1).succ = B by omega]
  rw [he]
  simp only [position,Nat.mul_zero,Nat.zero_sub]
  refine ⟨trivial,?_⟩
  omega

end TensorLimits.Scores
