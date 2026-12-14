import Geometry.Histories
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fresh Walsh signs and hereditary digit rank (Lemma 12.2)

The argument is over the rationals. Uniform probabilities are cleared
by multiplying by the cardinality of the sample space.
-/
namespace TensorLimits.Walsh
noncomputable section
open Module Finset Histories
open scoped Classical

section Energy
variable {I A : Type} [Fintype I]

def ip (x y : I → ℚ) := ∑ i, x i * y i

lemma ip_comm (x y : I → ℚ) : ip x y = ip y x := by
  simp only [ip,mul_comm]

lemma ip_sub (x y z : I → ℚ) : ip x (y-z) = ip x y - ip x z := by
  simp [ip,mul_sub,sum_sub_distrib]

lemma ip_scale (x y : I → ℚ) (c : ℚ) : ip x (c • y) = c * ip x y := by
  simp [ip,Finset.mul_sum,mul_left_comm]

lemma ip_pos {x : I → ℚ} (hx : x ≠ 0) : 0 < ip x x := by
  have hh : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := hh
  exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ i, mul_self_pos.mpr hi⟩

def lin (v : I → ℚ) : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun := ip v
  map_add' x y := by simp [ip,mul_add,sum_add_distrib]
  map_smul' c x := ip_scale v x c

def rem (v x : I → ℚ) := x - (ip v x / ip v v) • v

lemma rem_orth (v x : I → ℚ) (hv : v ≠ 0) : ip v (rem v x) = 0 := by
  rw [rem,ip_sub,ip_scale,div_mul_cancel₀ _ (ip_pos hv).ne',sub_self]

lemma split_energy (v x : I → ℚ) (hv : v ≠ 0) :
    ip x x = ip (rem v x) (rem v x) + (ip v x)^2 / ip v v := by
  have e : ip (rem v x) v = 0 := by rw [ip_comm,rem_orth v x hv]
  have h : ip (rem v x) (rem v x) = ip (rem v x) x := by
    conv_lhs => arg 2; unfold rem
    rw [ip_sub, ip_scale,e,mul_zero,sub_zero]
  rw [h,ip_comm (rem v x) x,rem,ip_sub,ip_scale, ip_comm x v]
  ring

/-- Trace bound obtained one direction at a time. It only requires a
second moment upper bound on the subspace in which the samples lie. -/
theorem energy (s : Finset A) (C : ℚ) (V : Submodule ℚ (I → ℚ)) (x : A → I → ℚ)
    (hx : ∀ a ∈ s, x a ∈ V)
    (hb : ∀ v ∈ V, ∑ a ∈ s, (ip v (x a))^2 ≤ C * ip v v) :
    ∑ a ∈ s, ip (x a) (x a) ≤ C * finrank ℚ V := by
  by_cases h : V = ⊥
  · subst V
    have he (a) (ha : a ∈ s) : x a = 0 := (Submodule.mem_bot _).mp (hx a ha)
    rw [sum_eq_zero (fun a ha => by simp [he a ha, ip])]
    simp
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let W := V ⊓ LinearMap.ker (lin v)
  have hs : W < V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hm : v ∈ W := he.symm ▸ hv
    exact (ip_pos hn).ne' hm.2
  let y := fun a => rem v (x a)
  have hy (a) (ha : a ∈ s) : y a ∈ W :=
    ⟨V.sub_mem (hx a ha) (V.smul_mem _ hv), rem_orth _ _ hn⟩
  have hw (w) (h : w ∈ W) : ∑ a ∈ s, (ip w (y a))^2 ≤ C * ip w w := by
    have he : ip w v = 0 := (ip_comm _ _).trans h.2
    simpa [y,rem,ip_sub,ip_scale,he] using hb w h.1
  have hr := energy s C W y hy hw
  have he : (∑ a ∈ s, (ip v (x a))^2) / ip v v ≤ C :=
    (div_le_iff₀ (ip_pos hn)).mpr (hb v hv)
  have hc : 0 ≤ C := le_trans (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (ip_pos hn).le) he
  have hd : finrank ℚ W + 1 ≤ finrank ℚ V := Submodule.finrank_lt_finrank_of_lt hs
  calc
    _ = (∑ a ∈ s, ip (y a) (y a)) + (∑ a ∈ s, (ip v (x a))^2) / ip v v := by
      rw [sum_div, ← sum_add_distrib]
      exact sum_congr rfl (fun a _ => split_energy v (x a) hn)
    _ ≤ C * finrank ℚ W + C := add_le_add hr he
    _ = C * ((finrank ℚ W : ℚ) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hc
termination_by finrank ℚ V
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hs


/-- Pairwise correlations imply the second moment identity. -/
theorem isotropic [Fintype A] [DecidableEq I] (f : A → I → ℚ)
    (hf : ∀ i j, ∑ a, f a i * f a j = if i = j then (Fintype.card A : ℚ) else 0)
    (v : I → ℚ) :
    ∑ a, (ip v (f a))^2 = Fintype.card A * ip v v := by
  calc
    _ = ∑ a, ∑ i, ∑ j, v i * v j * (f a i * f a j) := by
      refine sum_congr rfl (fun a _ => ?_)
      rw [ip,sq,sum_mul]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = ∑ i, ∑ j, v i * v j * (∑ a, f a i * f a j) := by
      rw [sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by simp [hf,ip,mul_sum,mul_comm]

theorem hit_bound [Fintype A] [DecidableEq I] (f : A → I → ℚ)
    (hf : ∀ i j, ∑ a, f a i * f a j = if i = j then (Fintype.card A : ℚ) else 0)
    (hn : ∀ a, ip (f a) (f a) = Fintype.card I)
    (V : Submodule ℚ (I → ℚ)) (hv : 64*finrank ℚ V < Fintype.card I) :
    (univ.filter fun a => f a ∈ V).card * 64 ≤ Fintype.card A := by
  let s := univ.filter fun a => f a ∈ V
  have hb (v) (_ : v ∈ V) : ∑ a ∈ s, (ip v (f a))^2 ≤ Fintype.card A * ip v v := by
    rw [← isotropic f hf v]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)
  have h := energy s (Fintype.card A) V f (fun a ha => (mem_filter.mp ha).2) hb
  simp only [hn,sum_const,nsmul_eq_mul] at h
  have h' : s.card * Fintype.card I ≤ Fintype.card A * finrank ℚ V := by exact_mod_cast h
  have e : (s.card*64) * Fintype.card I ≤ Fintype.card A * Fintype.card I := by
    calc
      _ = (s.card * Fintype.card I)*64 := by ring
      _ ≤ Fintype.card A * finrank ℚ V * 64 := Nat.mul_le_mul_right _ h'
      _ = Fintype.card A * (64*finrank ℚ V) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv.le
  exact Nat.le_of_mul_le_mul_right e (by omega)
end Energy

abbrev Tag (q : ℕ) := Fin q → Bool

variable {q : ℕ}

def dot (z : Tag q) (u : Fin q → ℤ) := ∑ i, if z i then u i else 0

def bit (x : Bool) : ℤ := if x then 1 else 0

def sign (x : ℤ) : ℚ := if x%2 = 0 then 1 else -1

def fresh (z : Tag q) (d : ℤ) (b : Tag q) := sign (d - dot z (fun i => bit (b i)))

def flip (i : Fin q) (b : Tag q) : Tag q := fun j => if j = i then !(b j) else b j

theorem flip_flip (i : Fin q) (b : Tag q) : flip i (flip i b) = b := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem flip_dot (z b : Tag q) (i : Fin q) :
    dot z (fun j => bit (flip i b j)) =
    dot z (fun j => bit (b j)) + (if z i then 1-2*bit (b i) else 0) := by
  have he (j : Fin q) :
      (if z j then bit (flip i b j) else 0) =
      (if z j then bit (b j) else 0) + if j = i then (if z i then 1-2*bit (b i) else 0) else 0 := by
    by_cases h : j = i
    · subst j; cases H : b i <;> cases K : z i <;> simp [flip,H,bit]
    · simp [flip,h]
  simp only [dot,he,sum_add_distrib]
  simp

theorem flip_fresh (z b : Tag q) (d : ℤ) (i : Fin q) :
    fresh z d (flip i b) = if z i then -fresh z d b else fresh z d b := by
  rw [fresh,flip_dot]
  cases h : z i
  · simp [fresh]
  · simp only [if_true,fresh,sign]
    split <;> split <;> first | omega | norm_num

theorem correlation (z w : Tag q) (d e : ℤ) (h : z ≠ w) :
    ∑ b, fresh z d b * fresh w e b = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ w i := by
    by_contra! hh
    exact h (funext hh)
  let E : Tag q ≃ Tag q := ⟨flip i,flip i,flip_flip i,flip_flip i⟩
  let g (b : Tag q) := fresh z d b * fresh w e b
  have he (b : Tag q) : g (E b) = -g b := by
    change fresh z d (flip i b) * fresh w e (flip i b) = -_
    rw [flip_fresh,flip_fresh]
    cases H : z i <;> cases K : w i <;> simp [H,K,g] at hi ⊢
  have hh := Equiv.sum_comp E g
  simp only [he,sum_neg_distrib] at hh
  change ∑ b, g b = 0
  linarith

def column (S : Finset (Tag q)) (d : S → ℤ) (b : Tag q) (z : S) :=
  fresh z.val (d z) b

theorem hit (S : Finset (Tag q)) (d : S → ℤ) (V : Submodule ℚ (S → ℚ))
    (h : 64 * finrank ℚ V < S.card) :
    (univ.filter fun b => column S d b ∈ V).card * 64 ≤ Fintype.card (Tag q) := by
  have sq (b : Tag q) (z : S) : column S d b z * column S d b z = 1 := by
    unfold column fresh sign
    split <;> norm_num
  refine hit_bound (column S d) ?_ ?_ V (by simpa using h)
  · intro z w
    by_cases he : z = w
    · subst w; simp [sq]
    · rw [if_neg he]
      exact correlation _ _ _ _ (fun h => he (Subtype.ext h))
  · intro b; simp [ip,sq]

/-! Rank growth. Each path is a sequence of q-bit draws, one draw for
each exposed binary place, in order of increasing significance. -/

abbrev Space (S : Finset (Tag q)) := Submodule ℚ (S → ℚ)
abbrev Node (S : Finset (Tag q)) := (S → ℤ) × Space S

variable (S : Finset (Tag q))

def advance (d : S → ℤ) (b : Tag q) (z : S) :=
  (d z - dot z.val (fun i => bit (b i))) / 2

def step (s : Node S) (b : Tag q) : Node S :=
  (advance S s.1 b, s.2 ⊔ Submodule.span ℚ {column S s.1 b})

def deficit (s : Node S) : ℕ :=
  if 64 * finrank ℚ s.2 < S.card then 2^(S.card - finrank ℚ s.2) else 0

theorem deficit_pos (s : Node S) :
    0 < deficit S s ↔ 64 * finrank ℚ s.2 < S.card := by
  unfold deficit
  split <;> simp_all

theorem grows (s : Node S) (b : Tag q) : s.2 ≤ (step S s b).2 := le_sup_left

theorem declines (s : Node S) (b : Tag q) : deficit S (step S s b) ≤ deficit S s := by
  have := Submodule.finrank_mono (grows S s b)
  unfold deficit
  split <;> split
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  all_goals first | exact Nat.zero_le _ | omega

theorem strict_grow (s : Node S) (b : Tag q) (h : column S s.1 b ∉ s.2) :
    finrank ℚ s.2 < finrank ℚ (step S s b).2 := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (grows S s b) ?_
  intro he
  have hc : column S s.1 b ∈ (step S s b).2 :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  exact h (he.symm ▸ hc)

theorem rare (s : Node S) :
    (heavy univ (deficit S) (step S) 2 s).card * 64 ≤ (univ : Finset (Tag q)).card := by
  rw [card_univ]
  by_cases hv : 64 * finrank ℚ s.2 < S.card
  · refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (hit S s.1 s.2 hv)
    intro b hb
    have hh := (mem_filter.mp hb).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra h
    have hg := strict_grow S s b h
    rw [deficit, if_pos hv, deficit] at hh
    split at hh
    next hf =>
      have he : S.card - finrank ℚ (step S s b).2 + 1 ≤ S.card - finrank ℚ s.2 := by omega
      have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) he
      rw [pow_succ'] at hp
      exact Nat.not_lt_of_ge hp hh
    next => simp at hh
  · have he : heavy univ (deficit S) (step S) 2 s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      have hh := (mem_filter.mp hb).2
      have hd := declines S s b
      have hz : deficit S s = 0 := by simp [deficit,hv]
      omega
    simp [he]

theorem tag_count (q : ℕ) : Fintype.card (Tag q) = 2^q := by
  simp [Tag]

theorem terminal_count (n : ℕ) (hn : 2^q ≤ n) (s : Node S) :
    (univ.filter fun w : Fin n → Tag q =>
      64 * finrank ℚ (finish (step S) n s w).2 < S.card).card * 64^(n-2^q) ≤
      (2 * 2^q)^n := by
  have hs : deficit S s < 2^(2^q+1) := by
    have hcard : S.card ≤ 2^q := by rw [← tag_count]; exact card_le_univ _
    unfold deficit
    split
    · exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega)
    · positivity
  have hb := weighted_count (p:=2) (Q:=64)
    (fun s b _ => declines S s b) (rare S) (n:=n) (a:=n-2^q) (d:=2^q+1) (by omega) hs
  rw [card_univ,tag_count,←live_count] at hb
  simpa only [card_filter,deficit_pos] using hb


/-! The carry calculation identifies the columns with the actual
integer digits. Weights start at one, so no zero-weight exception is
needed in the union bound. -/

def unpack : (n : ℕ) → (Fin n → Tag q) → Fin q → ℤ
  | 0, _, _ => 0
  | n+1, w, i => bit (w 0 i) + 2 * unpack n (Fin.tail w) i

def weights (n : ℕ) (w : Fin n → Tag q) (i : Fin q) := 1 + unpack n w i

theorem unpack_range (n : ℕ) (w : Fin n → Tag q) (i : Fin q) :
    0 ≤ unpack n w i ∧ unpack n w i < 2^n := by
  induction n with
  | zero => simp [unpack]
  | succ n ih =>
    have := ih (Fin.tail w)
    rw [unpack,Int.pow_succ]
    have : 0 ≤ (2:ℤ)^n := le_of_lt (Int.pow_pos (by decide))
    unfold bit
    split <;> omega

theorem weights_range (n : ℕ) (w : Fin n → Tag q) (i : Fin q) :
    1 ≤ weights n w i ∧ weights n w i ≤ 2^n := by
  have := unpack_range n w i
  unfold weights
  omega

theorem unpack_dot (z : Tag q) (n : ℕ) (w : Fin (n+1) → Tag q) :
    dot z (unpack (n+1) w) =
      dot z (fun i => bit (w 0 i)) + 2 * dot z (unpack n (Fin.tail w)) := by
  unfold dot
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [unpack]
  split <;> simp

def digit (x : ℤ) (j : ℕ) : ℚ := ((x / 2^j % 2 : ℤ) : ℚ)

theorem digit_succ (x : ℤ) (j : ℕ) : digit x (j+1) = digit (x/2) j := by
  simp only [digit,Int.ediv_ediv_of_nonneg (by decide : (0:ℤ) ≤ 2),pow_succ']

theorem head_digit (n : ℕ) (w : Fin (n+1) → Tag q) (d : S → ℤ) (z : S) :
    column S d (w 0) z = 1 - 2 * digit (d z - dot z.val (unpack (n+1) w)) 0 := by
  unfold column fresh sign digit
  rw [unpack_dot,pow_zero,Int.ediv_one]
  split
  next h =>
    rw [show (d z - (dot z.val (fun i => bit (w 0 i)) +
      2 * dot z.val (unpack n (Fin.tail w)))) % 2 = 0 by omega]
    norm_num
  next h =>
    rw [show (d z - (dot z.val (fun i => bit (w 0 i)) +
      2 * dot z.val (unpack n (Fin.tail w)))) % 2 = 1 by omega]
    norm_num

theorem tail_digit (n : ℕ) (w : Fin (n+1) → Tag q) (d : S → ℤ) (z : S) (j : ℕ) :
    digit (d z - dot z.val (unpack (n+1) w)) (j+1) =
      digit (advance S d (w 0) z - dot z.val (unpack n (Fin.tail w))) j := by
  rw [digit_succ,unpack_dot]
  unfold advance
  congr 1
  omega

theorem contains (n : ℕ) (w : Fin n → Tag q) (s : Node S) (V : Space S)
    (hV : s.2 ≤ V) (h1 : (fun _ => (1:ℚ)) ∈ V)
    (hd : ∀ j < n, (fun z => digit (s.1 z - dot z.val (unpack n w)) j) ∈ V) :
    (finish (step S) n s w).2 ≤ V := by
  induction n generalizing s with
  | zero => exact hV
  | succ n ih =>
    rw [finish]
    refine ih (Fin.tail w) (step S s (w 0)) ?_ ?_
    · refine sup_le hV (Submodule.span_le.mpr ?_)
      intro v hv
      have he : v = (fun _ => (1:ℚ)) -
          (2:ℚ) • (fun z : S => digit (s.1 z - dot z.val (unpack (n+1) w)) 0) := by
        rw [Set.mem_singleton_iff.mp hv]
        funext z
        exact head_digit S n w s.1 z
      rw [he]
      exact V.sub_mem h1 (V.smul_mem _ (hd 0 (by omega)))
    · intro j hj
      have he := hd (j+1) (by omega)
      simp only [tail_digit S n w s.1] at he
      exact he

/-- Column span of the matrix with rows (1,y(z)). It is defined even
on ineligible tags by taking the low bits of the signed difference. -/
def digitSpace (a : ℕ) (u : Fin q → ℤ) (t : ℤ) : Space S :=
  Submodule.span ℚ (insert (fun _ => (1:ℚ))
    {v | ∃ j < a, v = fun z : S => digit (t - dot z.val u) j})

def initial (t : ℤ) : Node S := (fun z => t - dot z.val (fun _ => 1), ⊥)

theorem contained {a n : ℕ} (ha : n ≤ a) (w : Fin n → Tag q) (t : ℤ) :
    (finish (step S) n (initial S t) w).2 ≤ digitSpace S a (weights n w) t := by
  refine contains S _ w _ _ bot_le (Submodule.subset_span (Set.mem_insert _ _)) ?_
  intro j hj
  refine Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j,by omega,?_⟩)
  funext z
  have he : dot z.val (weights n w) =
      dot z.val (fun _ => 1) + dot z.val (unpack n w) := by
    unfold dot
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    unfold weights
    split <;> simp
  simp [initial,he,sub_add_eq_sub_sub]

/-! Simultaneous selection and explicit parameters. -/

section Selection
variable {A B : Type} [Fintype A] [Fintype B]

theorem avoid (bad : A → Finset B) (Q R : ℕ)
    (h : ∀ a, (bad a).card * Q ≤ R)
    (hcount : Fintype.card A * R < Fintype.card B * Q) :
    ∃ b, ∀ a, b ∉ bad a := by
  by_contra! hh
  have he : (univ.biUnion bad) = univ := by
    ext b
    simp [hh b]
  have hc : Fintype.card B ≤ ∑ a, (bad a).card := by
    simpa [he] using card_biUnion_le (s := (univ : Finset A)) (t := bad)
  have hc' := Nat.mul_le_mul_right Q hc
  rw [sum_mul] at hc'
  have hs := sum_le_sum (s:=(univ:Finset A)) (fun a _ => h a)
  rw [sum_const,card_univ,smul_eq_mul] at hs
  exact not_lt_of_ge (hc'.trans hs) hcount
end Selection

abbrev Test (a q : ℕ) := Fin (2^(a+1)) × Finset (Tag q)

theorem test_count (a q : ℕ) : Fintype.card (Test a q) = 2^(a+1+2^q) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, tag_count, pow_add 2 (a+1)]

theorem volume {a h : ℕ} (hsize : a+1+2^q+h < 6*(h-2^q)) :
    Fintype.card (Test a q) * (2 * 2^q)^h <
      Fintype.card (Fin h → Tag q) * 64^(h-2^q) := by
  rw [test_count,Fintype.card_fun,Fintype.card_fin,tag_count,mul_pow,
    ← mul_assoc,← pow_add,mul_comm ((2^q : ℕ)^h),show (64:ℕ) = 2^6 by decide,← pow_mul 2 6 (h-2^q)]
  exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hsize)
    (by positivity)

/-- A single draw simultaneously succeeds at every integer t and every
subset. No restriction on membership of the tags in J_t is needed. -/
theorem select_weights {a h : ℕ} (ha : h ≤ a) (hsize : a+1+2^q+h < 6*(h-2^q)) :
    ∃ w : Fin h → Tag q, ∀ t : Fin (2^(a+1)), ∀ S : Finset (Tag q),
      S.card ≤ 64 * finrank ℚ (digitSpace S a (weights h w) t.val) := by
  let bad := fun p : Test a q => univ.filter (fun w : Fin h → Tag q =>
    64 * finrank ℚ (finish (step p.2) h (initial p.2 p.1.val) w).2 < p.2.card)
  have hin (p : Test a q) : (bad p).card * 64^(h-2^q) ≤ (2*2^q)^h :=
    terminal_count p.2 h (by omega) _
  obtain ⟨w,hw⟩ := avoid bad _ _ hin (volume hsize)
  refine ⟨w,?_⟩
  intro t S
  have hh := hw (t,S)
  simp only [bad,mem_filter,mem_univ,true_and,not_lt] at hh
  exact hh.trans (Nat.mul_le_mul_left 64 (Submodule.finrank_mono (contained S ha w t.val)))

/-- Finite form of Lemma 12.2. The q-bit tag space has cardinality m
with n/200 < m ≤ n/100. Offset one makes each weight positive. The
stronger hereditary statement here includes all subsets of the tag
space, since negative differences are interpreted modulo 2^a. -/
theorem hereditary_rank (n : ℕ) (hn : 200 ≤ n) :
    ∃ q a : ℕ, 0 < q ∧ a+q = n ∧ 100*2^q ≤ n ∧ n < 200*2^q ∧
    ∃ u : Fin q → ℤ, (∀ i, 0 < u i) ∧ (∑ i, u i) ≤ 2^a ∧
      ∀ t : ℤ, 0 ≤ t → t < 2^(a+1) → ∀ S : Finset (Tag q),
        S.card ≤ 64 * finrank ℚ (digitSpace S a u t) := by
  let q := (n/100).log2
  let a := n-q
  let h := a-q
  have hq : 0 < q := (Nat.le_log2 (by omega : n/100 ≠ 0)).mpr (by omega)
  have hm : 2^q ≤ n/100 := Nat.log2_self_le (by omega)
  have hm' : n/100 < 2^q*2 := by rw [← Nat.pow_succ]; exact Nat.lt_log2_self
  have hqm : q < 2^q := Nat.lt_two_pow_self
  have ha : a + q = n := by unfold a; omega
  have hh : h + q = a := by unfold h; omega
  have hsize : a+1+2^q+h < 6*(h-2^q) := by omega
  obtain ⟨w,hw⟩ := select_weights (by omega : h ≤ a) hsize
  refine ⟨q,a,hq,ha,by omega,by omega,weights h w,fun i => (weights_range h w i).1,?_,?_⟩
  · have hs := Finset.sum_le_sum (s := (univ : Finset (Fin q)))
      (fun i _ => (weights_range h w i).2)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    have hq' : (q : ℤ) ≤ 2^q := by exact_mod_cast hqm.le
    refine hs.trans ((mul_le_mul_of_nonneg_right hq' (by positivity : (0:ℤ) ≤ 2^h)).trans ?_)
    rw [← pow_add,Nat.add_comm,hh]
  · intro t ht ht' S
    have ht'' : t.toNat < 2^(a+1) := by
      have he : ((2^(a+1) : ℕ) : ℤ) = 2^(a+1) := by norm_cast
      omega
    have he : S.card ≤ 64 * finrank ℚ (digitSpace S a (weights h w) (t.toNat : ℤ)) :=
      hw ⟨t.toNat,ht''⟩ S
    rwa [Int.toNat_of_nonneg ht] at he

end
end TensorLimits.Walsh
