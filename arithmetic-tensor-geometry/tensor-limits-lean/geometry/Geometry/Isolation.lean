import Geometry.Walsh
import Mathlib.Data.Finset.Max

/-!
# Isolation of a minimum by small integer perturbations

The exchange step in Lemma 12.3. Costs are arbitrary integers. The
proof uses a discrete injection instead of real lower envelopes. For
each orientation of the competing slope, the slope of a minimizer
and the drawn integer modulo d+1 determine a bad draw.
-/
noncomputable section
namespace TensorLimits.Isolation
open Finset
open scoped Classical

variable {A : Type} {R s d : ℕ}

/-- x is optimal, y is within d of optimality, and slopes differ. -/
def Near (m c : A → ℤ) (d t : ℕ) (x y : A) :=
  (∀ z, c x + t * m x ≤ c z + t * m z) ∧
    c y + t * m y ≤ c x + t * m x + d ∧ m x ≠ m y

theorem right_bound {m c : A → ℤ} {x y x' y' : A} {t t' : ℕ}
    (hx : Near m c d t x y) (hx' : Near m c d t' x' y') (he : m x = m x')
    (h : m y < m x) : t' ≤ t + d := by
  have ha := hx.1 x'
  have hb := hx.2.1
  have hc := hx'.1 y
  rw [← he] at ha hc
  by_contra hh
  have hk : (d:ℤ) < (t':ℤ)-t := by omega
  have hp := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ m x - m y by omega)
    (show (0:ℤ) ≤ t'-t by omega)
  nlinarith

theorem left_bound {m c : A → ℤ} {x y x' y' : A} {t t' : ℕ}
    (hx : Near m c d t x y) (hx' : Near m c d t' x' y') (he : m x = m x')
    (h : m x < m y) : t ≤ t' + d := by
  have ha := hx.1 x'
  have hb := hx.2.1
  have hc := hx'.1 y
  rw [← he] at ha hc
  by_contra hh
  have hk : (d:ℤ) < (t:ℤ)-t' := by omega
  have hp := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ m y - m x by omega)
    (show (0:ℤ) ≤ t-t' by omega)
  nlinarith

theorem same_draw {m c : A → ℤ} {x y x' y' : A} {t t' : ℕ}
    (hx : Near m c d t x y) (hx' : Near m c d t' x' y') (he : m x = m x')
    (ho : (m x < m y ↔ m x' < m y')) (hr : t%(d+1) = t'%(d+1)) :
    t = t' := by
  have hb : t' ≤ t+d ∧ t ≤ t'+d := by
    by_cases h : m x < m y
    · exact ⟨left_bound hx' hx he.symm (ho.mp h),left_bound hx hx' he h⟩
    · have h' := mt ho.mpr h
      have := hx.2.2
      have := hx'.2.2
      exact ⟨right_bound hx hx' he (by omega),right_bound hx' hx he.symm (by omega)⟩
  have ha := Nat.div_add_mod t (d+1)
  have hb' := Nat.div_add_mod t' (d+1)
  rcases lt_trichotomy (t/(d+1)) (t'/(d+1)) with h|h|h
  · have hh := Nat.mul_le_mul_left (d+1) h
    rw [Nat.mul_succ] at hh
    omega
  · rw [h] at ha; omega
  · have hh := Nat.mul_le_mul_left (d+1) h
    rw [Nat.mul_succ] at hh
    omega

def bad (m c : A → ℤ) (d R : ℕ) : Finset (Fin R) :=
  univ.filter (fun t => ∃ x y, Near m c d t.val x y)

theorem near_count (m c : A → ℤ) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ s) (d R : ℕ) :
    (bad m c d R).card ≤ 2*s*(d+1) := by
  let B := bad m c d R
  have hn (t : B) : ∃ x y, Near m c d t.val.val x y :=
    (mem_filter.mp t.property).2
  choose x y h using hn
  let up := fun t => decide (m (x t) < m (y t))
  let gate := fun t => if up t then m (x t) else m (x t)-1
  have hg (t) : 0 ≤ gate t ∧ gate t < s := by
    have := hm (x t)
    have := hm (y t)
    have := (h t).2.2
    simp only [gate,up,decide_eq_true_eq]
    split <;> omega
  let code : B → Bool × Fin s × Fin (d+1) := fun t =>
    (up t, ⟨(gate t).toNat,by have := hg t; omega⟩, ⟨t.val.val%(d+1),Nat.mod_lt _ (by omega)⟩)
  have hc : Function.Injective code := by
    intro t u he
    have ha : up t = up u := congrArg Prod.fst he
    have hb : (gate t).toNat = (gate u).toNat :=
      congrArg (fun a => a.2.1.val) he
    have hr : t.val.val%(d+1) = u.val.val%(d+1) :=
      congrArg (fun a => a.2.2.val) he
    have hm' : m (x t) = m (x u) := by
      have he' : gate t = gate u := by have := hg t; have := hg u; omega
      simp only [gate,ha] at he'
      split at he' <;> omega
    have ho : m (x t) < m (y t) ↔ m (x u) < m (y u) := by
      simp only [up,decide_eq_decide] at ha
      exact ha
    exact Subtype.ext (Fin.ext (same_draw (h t) (h u) hm' ho hr))
  simpa [B,mul_assoc] using Fintype.card_le_of_injective code hc

variable {q : ℕ}

abbrev Draw (q R : ℕ) := Fin q → Fin R

/-- Double-counting an event by replacing one independent coordinate. -/
theorem fiber_count (p : Draw q R → Prop) [DecidablePred p] (i : Fin q) (L : ℕ)
    (h : ∀ w : Draw q R, (univ.filter fun a => p (Function.update w i a)).card ≤ L) :
    (univ.filter p).card * R ≤ Fintype.card (Draw q R) * L := by
  let swap : Draw q R × Fin R → Draw q R × Fin R :=
    fun e => (Function.update e.1 i e.2, e.1 i)
  have hswap : Function.Involutive swap := by
    intro e
    simp [swap]
  let E : Draw q R × Fin R ≃ Draw q R × Fin R := ⟨swap,swap,hswap,hswap⟩
  have he := Equiv.sum_comp E (fun e => if p e.1 then (1:ℕ) else 0)
  simp only [Fintype.sum_prod_type, E, Equiv.coe_fn_mk,swap] at he
  have hl := sum_le_sum (s := univ) (fun w _ => h w)
  rw [sum_const,card_univ,smul_eq_mul] at hl
  simp only [card_filter] at hl
  rw [he] at hl
  rw [card_filter,sum_mul]
  refine le_trans (sum_le_sum ?_) hl
  intro x _
  by_cases hx : p x <;> simp [hx]

def value (c : A → ℤ) (m : A → Fin q → ℤ) (w : Draw q R) (x : A) :=
  c x + ∑ i, (w i).val * m x i

def intercept (c : A → ℤ) (m : A → Fin q → ℤ) (w : Draw q R) (i : Fin q) (x : A) :=
  value c m w x - (w i).val * m x i

theorem update_value (c : A → ℤ) (m : A → Fin q → ℤ) (w : Draw q R) (i : Fin q) (a : Fin R)
    (x : A) : value c m (Function.update w i a) x =
      intercept c m w i x + a.val * m x i := by
  have he (j : Fin q) : ((Function.update w i a j).val : ℤ) * m x j =
      (w j).val * m x j + if j = i then (a.val - (w i).val : ℤ)*m x i else 0 := by
    by_cases h : j = i
    · subst j; simp; ring
    · simp [h]
  simp only [intercept,value,he,sum_add_distrib]
  simp
  ring

def fails (c : A → ℤ) (m : A → Fin q → ℤ) (d : ℕ) (i : Fin q) (w : Draw q R) : Prop :=
  ∃ x y, (∀ z, value c m w x ≤ value c m w z) ∧
    value c m w y ≤ value c m w x + d ∧ m x i ≠ m y i

theorem fails_count (c : A → ℤ) (m : A → Fin q → ℤ) (hm : ∀ x i, 0 ≤ m x i ∧ m x i ≤ s)
    (d R : ℕ) (i : Fin q) :
    (univ.filter (fails (R:=R) c m d i)).card * R ≤
      Fintype.card (Draw q R) * (2*s*(d+1)) := by
  apply fiber_count
  intro w
  refine le_trans (card_le_card ?_)
    (near_count (fun x => m x i) (intercept c m w i) (fun x => hm x i) d R)
  intro a ha
  obtain ⟨x,y,hx,hy,hh⟩ := (mem_filter.mp ha).2
  simp only [update_value] at hx hy
  exact mem_filter.mpr ⟨mem_univ _,x,y,hx,hy,hh⟩

theorem isolate (c : A → ℤ) (m : A → Fin q → ℤ) (hm : ∀ x i, 0 ≤ m x i ∧ m x i ≤ s)
    (hR : q*(2*s*(d+1)) < R) :
    ∃ w : Draw q R, ∀ x, (∀ z, value c m w x ≤ value c m w z) →
      ∀ y, m x ≠ m y → value c m w x + d < value c m w y := by
  let B (i : Fin q) := univ.filter (fails (R:=R) c m d i)
  have hi := fails_count c m hm d R
  have hh : Fintype.card (Fin q) * (Fintype.card (Draw q R) * (2*s*(d+1))) <
      Fintype.card (Draw q R) * R := by
    rw [Fintype.card_fin,mul_left_comm]
    apply Nat.mul_lt_mul_of_pos_left hR
    simp [Draw]
    exact pow_pos (by omega) _
  obtain ⟨w,hw⟩ := Walsh.avoid B R _ hi hh
  refine ⟨w,?_⟩
  intro x hx y hy
  by_contra! he
  obtain ⟨i,hi⟩ : ∃ i, m x i ≠ m y i := by
    by_contra! h
    exact hy (funext h)
  exact hw i (mem_filter.mpr ⟨mem_univ _,x,y,hx,he,hi⟩)

/-- The slope of a basis is the sum of its binary tags. -/
def slope (J : Finset (Walsh.Tag q)) (i : Fin q) : ℤ :=
  ∑ z ∈ J, Walsh.bit (z i)

theorem slope_range (J : Finset (Walsh.Tag q)) (i : Fin q) :
    0 ≤ slope J i ∧ slope J i ≤ J.card := by
  constructor
  · exact sum_nonneg (fun z _ => by unfold Walsh.bit; split <;> simp)
  · have he := sum_le_sum (s:=J) (fun z _ => show Walsh.bit (z i) ≤ 1 by
      unfold Walsh.bit; split <;> simp)
    simpa [slope] using he

theorem exchange {x y : Walsh.Tag q} {J : Finset (Walsh.Tag q)}
    (hx : x ∈ J) (hy : y ∉ J) : slope J ≠ slope (insert y (J.erase x)) := by
  intro h
  have hn : y ∉ J.erase x := fun hh => hy (mem_of_mem_erase hh)
  apply hy
  have he : y = x := by
    funext i
    have hi := congrFun h i
    unfold slope at hi
    rw [sum_insert hn,← add_sum_erase J _ hx] at hi
    cases H : x i <;> cases K : y i <;> simp [H,K,Walsh.bit] at hi ⊢
  rwa [he]

/-- The specific isolation assertion needed in the proof. Even if two
unrelated bases have equal slopes, no single exchange does. -/
theorem isolate_exchanges (bases : Finset (Finset (Walsh.Tag q))) (hne : bases.Nonempty)
    (hsize : ∀ J ∈ bases, J.card = s) (cost : Finset (Walsh.Tag q) → ℤ) (d : ℕ) :
    ∃ (w : Draw q (4*q*s*(2*d+5)+1)) (J : Finset (Walsh.Tag q)), J ∈ bases ∧
      (∀ K ∈ bases, value cost slope w J ≤ value cost slope w K) ∧
      ∀ x ∈ J, ∀ y ∉ J, insert y (J.erase x) ∈ bases →
        value cost slope w J + d < value cost slope w (insert y (J.erase x)) := by
  have hm (J : bases) (i : Fin q) : 0 ≤ slope J.val i ∧ slope J.val i ≤ s := by
    rw [← hsize _ J.property]
    exact slope_range _ _
  have hR : q * (2*s*(d+1)) < 4*q*s*(2*d+5)+1 := by
    have he : q * (2*s*(d+1)) = q*s*(2*(d+1)) := by ring
    rw [he]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left (q*s) (show 2*(d+1) ≤ 4*(2*d+5) by omega)) ?_
    rw [show q*s*(4*(2*d+5)) = 4*q*s*(2*d+5) by ring]
    omega
  obtain ⟨w,hw⟩ := isolate (fun J : bases => cost J.val) (fun J : bases => slope J.val) hm hR
  obtain ⟨J,hJ,hmin⟩ := exists_min_image bases (value cost slope w) hne
  refine ⟨w,J,hJ,hmin,?_⟩
  intro x hx y hy hK
  exact hw ⟨J,hJ⟩ (fun K => hmin _ K.property) ⟨_,hK⟩ (exchange hx hy)
end TensorLimits.Isolation
