import Geometry.JointLower
import Mathlib.Data.Nat.Lattice

/-! The all-advantages Boolean lower bound of Theorem 8.4.  The syntax
allows every binary truth function, both constants, unrestricted fan-out
and a free choice of output wire. The lower bound thus includes AND, OR
and NOT circuits. Gate budgets are positive even when no gates are used. -/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Prediction (head wireBits size_le floor_le log_le lg_mono lg_two)
open TensorLimits.Tails TensorLimits.Entropy
open Finset
open scoped Classical
noncomputable section

abbrev Wire (n s : ℕ) := (Fin n ⊕ Fin s) ⊕ Bool
abbrev Gate (n s : ℕ) := (Bool → Bool → Bool) × (Bool → Wire n s)
abbrev Code (n s : ℕ) := (Fin s → Gate n s) × Wire n s

variable {n s : ℕ}

def Legal (C : Code n s) : Prop :=
  ∀ i b j, (C.1 i).2 b = .inl (.inr j) → j < i

def read (x : Input n) (y : Fin s → Bool) : Wire n s → Bool
  | .inl (.inl i) => x i
  | .inl (.inr j) => y j
  | .inr b => b

def step (C : Code n s) (x : Input n) (y : Fin s → Bool) (i : Fin s) :=
  (C.1 i).1 (read x y ((C.1 i).2 false)) (read x y ((C.1 i).2 true))

def stage (C : Code n s) (x : Input n) : ℕ → Fin s → Bool
  | 0 => fun _ => false
  | t+1 => step C x (stage C x t)

def eval (C : Code n s) (x : Input n) := read x (stage C x s) C.2

theorem step_depends (C : Code n s) (hC : Legal C) (x : Input n)
    (y z : Fin s → Bool) (i : Fin s) (h : ∀ j < i, y j = z j) :
    step C x y i = step C x z i := by
  have hr (b : Bool) : read x y ((C.1 i).2 b) = read x z ((C.1 i).2 b) := by
    rcases hb : (C.1 i).2 b with (j|j)|c
    · rfl
    · exact h j (hC i b j hb)
    · rfl
  simp only [step,hr]

theorem stable (C : Code n s) (hC : Legal C) (x : Input n) (t u : ℕ)
    (i : Fin s) (ht : i.val < t) (hu : i.val < u) :
    stage C x t i = stage C x u i := by
  induction t generalizing u i with
  | zero => omega
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      apply step_depends C hC
      intro j hj
      exact ih u j (by omega) (by omega)

/-- Equivalence with the simultaneous gate equations, so the finite
descriptor determines the output even if auxiliary wire values are supplied. -/
theorem equations (C : Code n s) (hC : Legal C) (x : Input n) (y : Fin s → Bool) :
    (∀ i, y i = step C x y i) ↔ y = stage C x s := by
  constructor
  · intro hy
    have h (t : ℕ) (i : Fin s) (hi : i.val < t) : y i = stage C x t i := by
      induction t generalizing i with
      | zero => omega
      | succ t ih =>
        rw [hy i]
        apply step_depends C hC
        exact fun j hj => ih j (by omega)
    exact funext fun i => h s i i.isLt
  · rintro rfl i
    exact stable C hC x s (s+1) i i.isLt (by omega)

theorem count_codes (n s : ℕ) :
    Fintype.card (Code n s) ≤ 2^(10*head n (max 1 s)) := by
  let t := max 1 s
  let L := wireBits n t
  have hL : 0 < L := Nat.succ_pos _
  have hn : n+t+1 ≤ 2^L := Nat.lt_log2_self
  have ht : s ≤ t := le_max_right _ _
  have hp : 1 ≤ t := le_max_left _ _
  have hw : n+s+2 ≤ 2^(2*L) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (show L+1 ≤ 2*L by omega))
    rw [pow_succ]
    omega
  have hg : (2:ℕ)^(2^2)*(n+s+2)^2 ≤ 2^(8*L) := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Code,Gate,Wire,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,
    Fintype.card_fun,Fintype.card_fin]
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hg s) hw)
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change 8*L*s + 2*L ≤ 10*(t*L)
  rw [Nat.mul_assoc,mul_comm L s]
  have := Nat.mul_le_mul_right L ht
  have := Nat.le_mul_of_pos_left L hp
  omega

def bySize (n s W : ℕ) : Set (Input n → Bool) :=
  if head n (max 1 s) ≤ W then Set.range (eval (n:=n) (s:=s)) else ∅

theorem size_count (n s W : ℕ) : (bySize n s W).ncard ≤ 2^(10*W) := by
  unfold bySize
  split
  · rename_i h
    rw [← Set.image_univ]
    apply le_trans (Set.ncard_image_le (Set.toFinite _))
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    exact (count_codes n s).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · simp

def predictions (n W : ℕ) : Set (Input n → Bool) :=
  {f | ∃ s ∈ range (W+1), f ∈ bySize n s W}

theorem prediction_count (n W : ℕ) : (predictions n W).ncard ≤ 2^(11*W) := by
  apply le_trans (Products.union_bound (2^(10*W)) (range (W+1)) (fun s => bySize n s W)
    (fun s _ => size_count _ _ _))
  rw [card_range]
  apply le_trans (Nat.mul_le_mul_right _ (show W+1 ≤ 2^W from Nat.lt_two_pow_self))
  rw [← pow_add,show W+10*W = 11*W by omega]


/-- Positive gate budget s, allowing the circuit to use fewer gates. -/
def succeeds (T : Input n → Bool) (s : ℕ) (η : ℝ) : Prop :=
  0 < s ∧ ∃ j ≤ s, ∃ C : Code n j, Legal C ∧ (1/2+η)*2^n ≤ (hits (eval C) T : ℝ)

def scale (n : ℕ) (m : ℝ) : ℝ := max 1 (m / lg (n+m))

theorem pred_mem {j : ℕ} (C : Code n j) (hs : 0 < s) (hj : j ≤ s) :
    eval C ∈ predictions n (head n s) := by
  have ht : max 1 j ≤ s := max_le hs hj
  have hp : head n (max 1 j) ≤ head n s := by
    unfold head wireBits
    apply Nat.mul_le_mul ht
    apply Nat.succ_le_succ
    exact (Nat.le_log2 (by omega)).mpr
      ((Nat.log2_self_le (by omega : n+max 1 j ≠ 0)).trans (by omega))
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le (hj.trans (size_le _ _))),?_⟩
  rw [bySize,if_pos hp]
  exact ⟨C,rfl⟩

theorem scale_bound {m : ℝ} (hn : 2 ≤ n) (hs : 0 < s) (hm : 0 ≤ m)
    (h : m ≤ 14*(head n s : ℝ)) : scale n m ≤ 28*s := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hl : 1 ≤ lg (n+m) := lg_two.symm.le.trans
    (lg_mono (by norm_num) ((show (2:ℝ) ≤ n by exact_mod_cast hn).trans
      (le_add_of_nonneg_right hm)))
  have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) s)
  apply max_le (by linarith)
  rw [div_le_iff₀ (by linarith)]
  rcases le_total m (s:ℝ) with he|he
  · linarith
  · have hv := log_le (show 0 < n+s by omega)
    push_cast at hv
    have hh := lg_mono (by positivity) (add_le_add_right he (n:ℝ))
    have hq := mul_le_mul_of_nonneg_left (hv.trans hh) (Nat.cast_nonneg (α:=ℝ) s)
    unfold head wireBits at h
    push_cast at h
    linarith

/-- A single exceptional set works for every budget and every advantage,
with finite failure probability at most 1/(n+1). -/
theorem simultaneous (n : ℕ) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, ∀ (s : ℕ) (η : ℝ), 0 ≤ η → η ≤ 1/2 → succeeds T s η →
        η^2 * 2^n < 14*(head n s : ℝ) := by
  have hD : Fintype.card (Input n) = 2^n := by simp [Input]
  obtain ⟨bad,hb,ht⟩ := UniformTail.all_levels (predictions n) (n.log2+1) 11
    (by rw [hD]; positivity) (prediction_count n)
  refine ⟨bad,?_,?_⟩
  · rw [hD] at hb
    exact (Nat.mul_le_mul_left _ (show n+1 ≤ 2^(n.log2+1) from Nat.lt_log2_self)).trans hb
  rintro T hT s η hη he ⟨hs,j,hj,C,_,ha⟩
  have ht' := ht T hT _ (floor_le n s hs) (hs.trans_le (size_le _ _)) _
    (pred_mem C hs hj) η hη he
  rw [hD,Nat.cast_pow,Nat.cast_ofNat] at ht'
  norm_num at ht'
  exact ht' ha

theorem theorem_8_4_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, ∀ (s : ℕ) (η : ℝ), 0 < η → η ≤ 1/2 → succeeds T s η →
        scale n (η^2 * 2^n) ≤ 28*s := by
  obtain ⟨bad,hb,ht⟩ := simultaneous n
  exact ⟨bad,hb,fun T hT s η hp he h =>
    scale_bound hn h.1 (by positivity) (ht T hT s η hp.le he h).le⟩


/-! Existence of the least cost. A Boolean combination of two circuits
uses disjoint copies of their gates and one final gate. -/
variable {t : ℕ}

def rename (f : Fin s → Fin t) : Wire n s → Wire n t
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr j) => .inl (.inr (f j))
  | .inr b => .inr b

def transfer (f : Fin s → Fin t) (g : Gate n s) : Gate n t :=
  (g.1,fun b => rename f (g.2 b))

theorem read_rename (x : Input n) (y : Fin t → Bool) (f : Fin s → Fin t)
    (w : Wire n s) : read x y (rename f w) = read x (y ∘ f) w := by
  rcases w with (i|j)|b <;> rfl

theorem eval_rename (C : Code n s) (D : Code n t) (hC : Legal C) (hD : Legal D)
    (f : Fin s → Fin t) (hf : ∀ i, D.1 (f i) = transfer f (C.1 i)) (x : Input n) :
    read x (stage D x t) (rename f C.2) = eval C x := by
  have he : stage D x t ∘ f = stage C x s := by
    apply (equations C hC x _).mp
    intro i
    have h := (equations D hD x _).mpr rfl (f i)
    simpa only [Function.comp_apply,step,hf,transfer,read_rename] using h
  rw [read_rename,he]
  rfl

def left (t : ℕ) (i : Fin s) : Fin (s+t+1) := (i.castAdd t).castSucc
def right (s : ℕ) (i : Fin t) : Fin (s+t+1) := (i.natAdd s).castSucc

def combine (C : Code n s) (D : Code n t) (g : Bool → Bool → Bool) :
    Code n (s+t+1) :=
  (fun i => Fin.lastCases (motive := fun _ => Gate n (s+t+1))
    (g,fun b => if b then rename (right s) D.2 else rename (left t) C.2)
    (fun j => Fin.addCases (motive := fun _ => Gate n (s+t+1))
      (fun a => transfer (left t) (C.1 a)) (fun a => transfer (right s) (D.1 a)) j) i,
    .inl (.inr (Fin.last (s+t))))

lemma renamed_gate (f : Fin s → Fin t) (w : Wire n s) (j : Fin t)
    (h : rename f w = .inl (.inr j)) : ∃ i, w = .inl (.inr i) ∧ j = f i := by
  rcases w with (i|i)|b <;> simp [rename] at h
  exact ⟨i,rfl,h.symm⟩

theorem combine_legal (C : Code n s) (D : Code n t) (g : Bool → Bool → Bool)
    (hC : Legal C) (hD : Legal D) : Legal (combine C D g) := by
  intro i b j h
  cases i using Fin.lastCases with
  | last =>
    simp only [combine,Fin.lastCases_last] at h
    split at h
    · obtain ⟨a,_,rfl⟩ := renamed_gate _ _ _ h
      exact Fin.castSucc_lt_last _
    · obtain ⟨a,_,rfl⟩ := renamed_gate _ _ _ h
      exact Fin.castSucc_lt_last _
  | cast i =>
    cases i using Fin.addCases with
    | left i =>
      simp only [combine,Fin.lastCases_castSucc,Fin.addCases_left,transfer] at h
      obtain ⟨a,ha,rfl⟩ := renamed_gate _ _ _ h
      exact hC i b a ha
    | right i =>
      simp only [combine,Fin.lastCases_castSucc,Fin.addCases_right,transfer] at h
      obtain ⟨a,ha,rfl⟩ := renamed_gate _ _ _ h
      exact Nat.add_lt_add_left (hD i b a ha) s

theorem eval_combine (C : Code n s) (D : Code n t) (g : Bool → Bool → Bool)
    (hC : Legal C) (hD : Legal D) (x : Input n) :
    eval (combine C D g) x = g (eval C x) (eval D x) := by
  have h := combine_legal C D g hC hD
  have hl := eval_rename C _ hC h (left t) (by intro i; simp [combine,left]) x
  have hr := eval_rename D _ hD h (right s) (by intro i; simp only [combine,right,Fin.lastCases_castSucc,Fin.addCases_right]) x
  change stage (combine C D g) x _ (Fin.last (s+t)) = _
  rw [(equations _ h x _).mpr rfl]
  rw [step]
  have hv : (combine C D g).1 (Fin.last (s+t)) =
      (g,fun b => if b then rename (right s) D.2 else rename (left t) C.2) := by simp [combine]
  rw [hv]
  simp [hl,hr]

def Computes (P : Set (Input n)) : Prop :=
  ∃ s, ∃ C : Code n s, Legal C ∧ ∀ x, eval C x = true ↔ x ∈ P

theorem empty_computes : Computes (∅ : Set (Input n)) := by
  refine ⟨0,(Fin.elim0,.inr false),fun i => Fin.elim0 i,fun x => ?_⟩
  change false = true ↔ _
  simp

theorem projection (i : Fin n) : Computes {x : Input n | x i = true} := by
  exact ⟨0,(Fin.elim0,.inl (.inl i)),fun j => Fin.elim0 j,fun _ => Iff.rfl⟩

theorem Computes.compl {A : Set (Input n)} (ha : Computes A) : Computes Aᶜ := by
  obtain ⟨s,C,hC,h⟩ := ha
  refine ⟨_,combine C C (fun a _ => !a),combine_legal _ _ _ hC hC,fun x => ?_⟩
  rw [eval_combine _ _ _ hC hC,Set.mem_compl_iff,← h]
  cases eval C x <;> decide

theorem Computes.union {A B : Set (Input n)} (ha : Computes A) (hb : Computes B) :
    Computes (A ∪ B) := by
  obtain ⟨s,C,hC,h⟩ := ha
  obtain ⟨t,D,hD,k⟩ := hb
  refine ⟨_,combine C D (· || ·),combine_legal _ _ _ hC hD,fun x => ?_⟩
  rw [eval_combine _ _ _ hC hD,Set.mem_union,← h,← k]
  simp

theorem finite_or {α : Type} (I : Finset α) (A : α → Set (Input n))
    (h : ∀ i, Computes (A i)) : Computes {x | ∃ i ∈ I, x ∈ A i} := by
  induction I using Finset.induction_on with
  | empty =>
    simpa using (empty_computes (n:=n))
  | @insert a I _ ih =>
    have he : {x | ∃ i ∈ insert a I, x ∈ A i} = A a ∪ {x | ∃ i ∈ I, x ∈ A i} := by
      ext x
      simp
    rw [he]
    exact (h a).union ih

theorem singleton_computes (x : Input n) : Computes ({x} : Set (Input n)) := by
  let A := fun i : Fin n => {y : Input n | y i ≠ x i}
  have ha (i) : Computes (A i) := by
    cases hx : x i with
    | false =>
      simp only [A,hx,Bool.not_eq_false]
      exact projection i
    | true =>
      simp only [A,hx]
      exact (projection i).compl
  have he : ({x} : Set (Input n)) = {y | ∃ i ∈ univ, y ∈ A i}ᶜ := by
    ext y
    simp [A,funext_iff]
  rw [he]
  exact (finite_or univ A ha).compl

theorem every_table (T : Input n → Bool) : ∃ j, ∃ C : Code n j, Legal C ∧ eval C = T := by
  obtain ⟨j,C,hC,h⟩ := finite_or (univ.filter fun x => T x) (fun x => {x})
    (singleton_computes (n:=n))
  refine ⟨j,C,hC,?_⟩
  funext x
  exact Bool.eq_iff_iff.mpr (by simpa using h x)

def leastCost (T : Input n → Bool) (η : ℝ) := sInf {s | succeeds T s η}

theorem leastCost_spec (T : Input n → Bool) {η : ℝ} (he : η ≤ 1/2) :
    IsLeast {s | succeeds T s η} (leastCost T η) := by
  obtain ⟨j,C,hC,h⟩ := every_table T
  have hn : {s | succeeds T s η}.Nonempty := by
    refine ⟨j+1,Nat.succ_pos _,j,Nat.le_succ _,C,hC,?_⟩
    rw [h]
    have hD : hits T T = 2^n := by simp [hits,Input]
    rw [hD,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right (show (1:ℝ)/2+η ≤ 1 by linarith)
      (by positivity : (0:ℝ) ≤ 2^n)).trans (by simp)
  exact ⟨Nat.sInf_mem hn,fun _ h => Nat.sInf_le h⟩


theorem least_cost_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
        scale n (η^2 * 2^n) ≤ 28*leastCost T η := by
  obtain ⟨bad,hb,ht⟩ := theorem_8_4_lower n hn
  exact ⟨bad,hb,fun T hT η hp he => ht _ hT _ η hp he (leastCost_spec T he).1⟩

/-- At fixed positive advantage the cost is at least η² 2ⁿ / (56 n). -/
theorem fixed_advantage (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
        η^2 * 2^n ≤ 56*n*leastCost T η := by
  obtain ⟨bad,hb,ht⟩ := least_cost_lower n hn
  refine ⟨bad,hb,?_⟩
  intro T hT η hp he
  have h := ht T hT η hp he
  let m := η^2 * 2^n
  have hm : 0 ≤ m := by unfold m; positivity
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ lg (n+m) := lg_two.symm.le.trans
    (lg_mono (by norm_num) (hn'.trans (le_add_of_nonneg_right hm)))
  have hk : (n:ℝ)+m ≤ 2^(n+1) := by
    have h1 : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    have h2 := mul_le_mul_of_nonneg_right (show η^2 ≤ 1 by nlinarith)
      (show (0:ℝ) ≤ 2^n by positivity)
    unfold m
    rw [pow_succ (2:ℝ) n]
    linarith
  have hu : lg (n+m) ≤ 2*n := by
    apply le_trans (lg_mono (by linarith) hk)
    rw [Prediction.lg_dyadic]
    push_cast
    linarith
  have ha : m / lg (n+m) ≤ 28*leastCost T η := (le_max_right _ _).trans h
  exact ((div_le_iff₀ (by linarith : 0 < lg (n+m))).mp ha).trans
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (by ring_nf; exact le_rfl))

/-- The two lower bounds hold on the same table at all real advantages.
The arithmetic statement here is for the explicit finite-depth model
and even moduli of Theorem 10.1. -/
def JointHard (T : Input n → Bool) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 →
    scale n (η^2 * 2^n) ≤ 28*leastCost T η ∧
    ∀ (s b r : ℕ) (w : ℤ) (K : ℚ), w % 2 = 0 → 2 < K →
      Prediction.succeeds T s b r η w K →
      Prediction.scaleJ n (min b r) r (η^2 * 2^n) ≤ 640*s

theorem joint_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2 * 2^(2^n) ∧
      ∀ T ∉ bad, JointHard T := by
  obtain ⟨A,hA,ha⟩ := least_cost_lower n hn
  obtain ⟨B,hB,hb⟩ := Prediction.theorem_10_1_lower n hn
  refine ⟨A ∪ B,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_right _ (card_union_le A B))
    rw [Nat.add_mul,two_mul]
    exact Nat.add_le_add hA hB
  intro T hT η hp he
  simp only [mem_union,not_or] at hT
  exact ⟨ha T hT.1 η hp he,fun s b r w K => hb T hT.2 s b r η w K hp he⟩

theorem exists_joint (n : ℕ) (hn : 2 ≤ n) : ∃ T : Input n → Bool, JointHard T := by
  obtain ⟨B,hb,ht⟩ := joint_lower n hn
  have hc : B.card < (univ : Finset (Input n → Bool)).card := by
    simp only [card_univ,Fintype.card_fun,Input,Fintype.card_fin,Fintype.card_bool]
    by_contra! h
    have hp : 0 < 2^(2^n) := by positivity
    have hh := Nat.mul_le_mul h (show 3 ≤ n+1 by omega)
    omega
  obtain ⟨T,_,hT⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨T,ht T hT⟩


/-! Finite integer test for the Boolean lower bound. Squaring the
nonnegative excess count removes the quantifier over real advantages. -/
theorem integer_test (D H W : ℕ) (hd : 0 < D) (hh : H ≤ D) (hw : 0 < W) :
    (2*H-D)^2 < 56*W*D ↔
      ∀ η : ℝ, 0 ≤ η → η ≤ 1/2 → (1/2+η)*D ≤ H → η^2*D < 14*W := by
  have hp : (0:ℝ) < D := by exact_mod_cast hd
  constructor
  · intro h η hη _ hs
    have ht : (↑(2*H-D:ℕ):ℝ)^2 < 56*W*D := by exact_mod_cast h
    have ha : (2:ℝ)*H ≤ ↑(2*H-D:ℕ)+(D:ℝ) := by
      exact_mod_cast (show 2*H ≤ (2*H-D)+D by omega)
    have hu := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*η*D)
      (show 2*η*D ≤ (↑(2*H-D:ℕ):ℝ) by linarith) 2
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  · intro h
    by_cases hz : 2*H ≤ D
    · rw [Nat.sub_eq_zero_of_le hz]
      simp only [Nat.zero_pow (by decide : 0 < 2)]
      positivity
    let g : ℝ := ↑(2*H-D:ℕ)
    have hg : g = 2*H-(D:ℝ) := by
      unfold g
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    let η := g/(2*D)
    have he : η*(2*D) = g := div_mul_cancel₀ _ (by positivity)
    have hη : 0 ≤ η := by unfold η g; positivity
    have hH : (H:ℝ) ≤ D := by exact_mod_cast hh
    have hu : η ≤ 1/2 := by
      unfold η
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hv := h η hη hu (by linarith)
    have hm : g^2 < 56*(W:ℝ)*D := by
      rw [← he]
      linarith [mul_lt_mul_of_pos_right hv hp]
    unfold g at hm
    exact_mod_cast hm

def Checked (T : Input n → Bool) : Prop :=
  ∀ j : Fin (2^n+1), head n (max 1 j.val) ≤ 2^n →
    ∀ C : Code n j.val, Legal C →
      (2 * hits (eval C) T - 2^n)^2 < 56 * head n (max 1 j.val) * 2^n

instance (T : Input n → Bool) : Decidable (Checked T) := by
  unfold Checked Legal
  infer_instance

theorem hits_le (f T : Input n → Bool) : hits f T ≤ 2^n := by
  unfold hits
  apply le_trans (card_filter_le _ _)
  simp [Input]

theorem checked_iff (T : Input n → Bool) : Checked T ↔
    ∀ (s : ℕ) (η : ℝ), 0 ≤ η → η ≤ 1/2 → succeeds T s η → η^2*2^n < 14*(head n s : ℝ) := by
  constructor
  · rintro h s η hp he ⟨hs,j,hj,C,hC,ha⟩
    have hm : max 1 j ≤ s := max_le hs hj
    have hw : head n (max 1 j) ≤ head n s := by
      unfold head wireBits
      apply Nat.mul_le_mul hm
      apply Nat.succ_le_succ
      exact (Nat.le_log2 (by omega)).mpr
        ((Nat.log2_self_le (by omega : n+max 1 j ≠ 0)).trans (by omega))
    by_cases ht : head n (max 1 j) ≤ 2^n
    · have hh := h ⟨j,by have := size_le n (max 1 j); omega⟩ ht C hC
      have hv := (integer_test _ _ _ (by positivity : 0 < 2^n)
        (hits_le (eval C) T) ((show 0 < max 1 j by omega).trans_le (size_le _ _))).mp hh
      push_cast at hv
      exact (hv η hp he ha).trans_le (by exact_mod_cast Nat.mul_le_mul_left 14 hw)
    · have hu : (2:ℝ)^n < head n s := by
        exact_mod_cast (show 2^n < head n s by omega)
      have := mul_le_mul_of_nonneg_right (show η^2 ≤ 1 by nlinarith)
        (by positivity : (0:ℝ) ≤ 2^n)
      linarith
  · intro h j _ C hC
    have hp : 0 < max 1 j.val := by omega
    apply (integer_test _ _ _ (by positivity) (hits_le _ _) (hp.trans_le (size_le _ _))).mpr
    push_cast
    intro η hη he ha
    exact h _ η hη he ⟨hp,j.val,le_max_right _ _,C,hC,ha⟩


theorem checked_many (n : ℕ) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, Checked T := by
  obtain ⟨B,hB,h⟩ := simultaneous n
  exact ⟨B,hB,fun T hT => (checked_iff T).mpr (h T hT)⟩

theorem checked_exists (n : ℕ) (hn : 0 < n) : ∃ T : Input n → Bool, Checked T := by
  obtain ⟨B,hb,ht⟩ := checked_many n
  have hc : B.card < (univ : Finset (Input n → Bool)).card := by
    simp only [card_univ,Fintype.card_fun,Input,Fintype.card_fin,Fintype.card_bool]
    by_contra! h
    have hp : 0 < 2^(2^n) := by positivity
    have hh := Nat.mul_le_mul h (show 2 ≤ n+1 by omega)
    omega
  obtain ⟨T,_,hT⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨T,ht T hT⟩

end

/-! Deterministic exhaustive selection for the Boolean lower tests.
No resource bound is claimed for this enumeration. -/
section
variable {α : Type} [DecidableEq α]

def words : List α → List (α → Bool)
  | [] => [fun _ => false]
  | a::l => [false,true].flatMap fun b =>
      (words l).map fun f x => if x = a then b else f x

theorem words_complete (l : List α) (f : α → Bool) :
    ∃ g ∈ words l, ∀ x ∈ l, g x = f x := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp [words],by simp⟩
  | cons a l ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨fun x => if x = a then f a else g x,?_,?_⟩
    · rw [words]
      exact List.mem_flatMap.mpr ⟨f a,by cases f a <;> simp,
        List.mem_map.mpr ⟨g,hg,rfl⟩⟩
    intro x hx
    by_cases he : x = a
    · simp [he]
    · simp only [if_neg he]
      exact h x (by simpa [he] using hx)

theorem all_words (l : List α) (hl : ∀ a, a ∈ l) (f : α → Bool) : f ∈ words l := by
  obtain ⟨g,hg,h⟩ := words_complete l f
  rwa [← show g = f from funext fun a => h a (hl a)]

def search (n : ℕ) : Option (Input n → Bool) :=
  (words (words (List.finRange n))).find? fun T => decide (Checked T)

theorem search_spec (n : ℕ) (hn : 0 < n) :
    ∃ T, search n = some T ∧ Checked T := by
  have h : (search n).isSome := by
    obtain ⟨T,hT⟩ := checked_exists n hn
    exact List.find?_isSome.mpr
      ⟨T,all_words _ (all_words _ List.mem_finRange) _,decide_eq_true hT⟩
  cases he : search n with
  | none => simp [he] at h
  | some T =>
    refine ⟨T,rfl,?_⟩
    unfold search at he
    have hchecked := List.find?_some he
    exact of_decide_eq_true hchecked

theorem search_lower (n : ℕ) (hn : 2 ≤ n) :
    ∃ T, search n = some T ∧ ∀ η : ℝ, 0 < η → η ≤ 1/2 →
      scale n (η^2 * 2^n) ≤ 28*leastCost T η := by
  obtain ⟨T,hT,h⟩ := search_spec n (by omega)
  refine ⟨T,hT,?_⟩
  intro η hp he
  have hs : succeeds T (leastCost T η) η := (leastCost_spec T he).1
  exact scale_bound hn hs.1 (by positivity) ((checked_iff T).mp h _ η hp.le he hs).le

end
end TensorLimits.BooleanPrediction
