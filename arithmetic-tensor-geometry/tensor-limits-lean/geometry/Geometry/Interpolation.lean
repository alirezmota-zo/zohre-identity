import Geometry.Isolation
import TensorLimits.Depth
import Mathlib.Algebra.Polynomial.Div

/-!
# Quantitative local polynomial evaluation for Lemma 12.3

The starting witness can be a single integer specialization. A univariate
division argument then loses at most B digits per degree on the range
0,...,2^B-1. Interpolating a coordinate at a time gives simultaneous bounds
without choosing a good coefficient.
-/

noncomputable section
namespace TensorLimits.Interpolation
open Depth Finset Polynomial Isolation
open scoped Classical

def Deep (a : ℕ) (x : ℚ) : Prop := ∃ z, Local z ∧ x = 2^a * z

variable {a b n B : ℕ} {x y : ℚ}

lemma Deep.add (hx : Deep a x) (hy : Deep a y) : Deep a (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u+v,hu.add hv,by ring⟩

lemma Deep.sub (hx : Deep a x) (hy : Deep a y) : Deep a (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨u+(-1:ℤ)*v,hu.add ((Local.int (-1)).mul hv),?_⟩
  push_cast
  ring

lemma Deep.scale (hx : Deep a x) (hy : Local y) : Deep a (y*x) := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨y*u,hy.mul hu,by ring⟩

lemma Deep.weaken (hx : Deep a x) (h : b ≤ a) : Deep b x := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨2^c*u,(Local.two.pow c).mul hu,by rw [pow_add,mul_assoc]⟩

theorem small_den (B : ℕ) (m : ℤ) (hm : m ≠ 0) (hb : m.natAbs ≤ 2^B) :
    ∃ u : ℚ, Local u ∧ m*u = 2^B := by
  by_cases ho : m%2 = 1
  · have hh : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have hq : ((2^B : ℤ) : ℚ) = 2^B := by norm_cast
    exact ⟨2^B / m, ⟨2^B,m,ho,by rw [div_mul_cancel₀ _ hh,hq]⟩,by
      rw [mul_comm,div_mul_cancel₀ _ hh]⟩
  cases B with
  | zero => simp only [pow_zero] at hb; omega
  | succ B =>
    rw [Nat.pow_succ] at hb
    obtain ⟨u,hu,he⟩ := small_den B (m/2) (by omega) (by omega)
    have hh : (m:ℚ) = 2 * ((m/2 : ℤ) : ℚ) := by exact_mod_cast (show m = 2*(m/2) by omega)
    exact ⟨u,hu,by rw [hh,mul_assoc,he,pow_succ']⟩

lemma Deep.cancel (m : ℤ) (hm : m ≠ 0) (hb : m.natAbs ≤ 2^B)
    (hx : Deep (a+B) ((m:ℚ)*x)) : Deep a x := by
  obtain ⟨u,hu,he⟩ := small_den B m hm hb
  obtain ⟨z,hz,hx⟩ := hx
  refine ⟨u*z,hu.mul hz,?_⟩
  apply mul_left_cancel₀ (show (m:ℚ) ≠ 0 by exact_mod_cast hm)
  rw [hx,pow_add,← he]
  ring

/-- The cardinality of a single bad fiber is at most the degree. -/
theorem few_values (B a : ℕ) (d : ℕ) (P : ℚ[X]) (hd : P.natDegree ≤ d)
    (v : ℤ) (hv : ¬ Deep a (P.eval v)) :
    (univ.filter fun i : Fin (2^B) => Deep (a+B*d) (P.eval i.val)).card ≤ d := by
  induction d generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)] at hv ⊢
    simp at hv
    simp [hv]
  | succ d ih =>
    let H := univ.filter (fun i : Fin (2^B) => Deep (a+B*(d+1)) (P.eval i.val))
    by_cases h : H.Nonempty
    · obtain ⟨i,hi⟩ := h
      let t := (i.val : ℚ)
      have ht : Deep (a+B*(d+1)) (P.eval t) := (mem_filter.mp hi).2
      obtain ⟨Q,hQ⟩ : ∃ Q, P-C (P.eval t) = (X-C t)*Q := X_sub_C_dvd_sub_C_eval
      have he (y : ℚ) : P.eval y - P.eval t = (y-t)*Q.eval y := by
        simpa only [eval_sub,eval_mul,eval_X,eval_C] using congrArg (eval y) hQ
      have hn : ¬Deep a (Q.eval v) := by
        intro hh
        apply hv
        have hL : Local ((v:ℚ)-t) := by
          have h' := Local.int (v-(i.val:ℤ))
          simpa [t] using h'
        have hh' := (hh.scale hL).add (ht.weaken (show a ≤ a+B*(d+1) by omega))
        rwa [← he,sub_add_cancel] at hh'
      have hne : Q ≠ 0 := by
        intro h0
        apply hn
        rw [h0,eval_zero]
        exact ⟨0,Local.zero,by simp⟩
      have hdeg : Q.natDegree ≤ d := by
        have hg := natDegree_sub_le P (C (P.eval t))
        rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C,natDegree_C] at hg
        omega
      have hh := ih Q hdeg hn
      have hsub : H.erase i ⊆ univ.filter (fun j : Fin (2^B) =>
          Deep (a+B*d) (Q.eval j.val)) := by
        intro j hj
        obtain ⟨hj',hj⟩ := mem_erase.mp hj
        have hji : j.val ≠ i.val := fun e => hj' (Fin.ext e)
        have hg : Deep (a+B*(d+1)) (P.eval (j.val : ℚ) - P.eval t) :=
          Deep.sub (mem_filter.mp hj).2 ht
        rw [he,Nat.mul_succ,← Nat.add_assoc] at hg
        have hlt := i.isLt
        have hlt' := j.isLt
        refine mem_filter.mpr ⟨mem_univ _,Deep.cancel ((j.val:ℤ)-i.val) (by omega)
          (B:=B) (by omega) ?_⟩
        simpa [t] using hg
      have := (card_le_card hsub).trans hh
      change H.card ≤ d+1
      rw [← card_erase_add_one hi]
      omega
    · change H.card ≤ d+1
      rw [not_nonempty_iff_eq_empty.mp h]
      simp

variable {q d : ℕ}

def Individual (F : (Fin q → ℤ) → ℚ) (d : ℕ) :=
  ∀ (u : Fin q → ℤ) (i : Fin q), ∃ p : ℚ[X], p.natDegree ≤ d ∧
    ∀ x : ℤ, F (Function.update u i x) = p.eval (x : ℚ)

def partialDraw (v : Fin q → ℤ) (w : Draw q (2^B)) (j : ℕ) (i : Fin q) : ℤ :=
  if i.val < j then (w i).val else v i

theorem at_place (v : Fin q → ℤ) (w : Draw q (2^B)) (i : Fin q) (z : Fin (2^B)) :
    partialDraw v (Function.update w i z) i.val = partialDraw v w i.val ∧
    partialDraw v (Function.update w i z) (i.val+1) =
      Function.update (partialDraw v w i.val) i z.val := by
  constructor
  · funext j
    by_cases h : j = i <;> simp [partialDraw,h]
  · funext j
    by_cases h : j = i
    · subst j; simp [partialDraw]
    · have he : j.val < i.val+1 ↔ j.val < i.val := by
        have hh : j.val ≠ i.val := fun he => h (Fin.ext he)
        omega
      simp [partialDraw,h,he]

def crossed (F : (Fin q → ℤ) → ℚ) (v : Fin q → ℤ) (B a d : ℕ)
    (i : Fin q) (w : Draw q (2^B)) :=
  (¬Deep (a+B*d*i.val) (F (partialDraw v w i.val))) ∧
     Deep (a+B*d*(i.val+1)) (F (partialDraw v w (i.val+1)))

theorem cross_count {F : (Fin q → ℤ) → ℚ} (hF : Individual F d)
    (v : Fin q → ℤ) (B a : ℕ) (i : Fin q) :
    (univ.filter (crossed F v B a d i)).card * 2^B ≤ Fintype.card (Draw q (2^B)) * d := by
  apply fiber_count _ i
  intro w
  obtain ⟨P,hP,he⟩ := hF (partialDraw v w i.val) i
  have hv : P.eval (v i : ℚ) = F (partialDraw v w i.val) := by
    have h : partialDraw v w i.val i = v i := by simp [partialDraw]
    exact (he (v i)).symm.trans (by rw [← h,Function.update_eq_self])
  by_cases h : Deep (a+B*d*i.val) (F (partialDraw v w i.val))
  · have hz : ∀ z : Fin (2^B), ¬crossed F v B a d i (Function.update w i z) := by
      intro z hz
      exact hz.1 (by rw [(at_place _ _ _ _).1]; exact h)
    simp [hz]
  · rw [← hv] at h
    refine le_trans (card_le_card ?_) (few_values B _ d P hP (v i) h)
    intro z hz
    have hd := (mem_filter.mp hz).2.2
    rw [(at_place _ _ _ _).2,he,Nat.mul_succ,← Nat.add_assoc] at hd
    exact mem_filter.mpr ⟨mem_univ _,hd⟩

lemma transition (D : ℕ → Prop) (n : ℕ) (h0 : ¬D 0) (hn : D n) :
    ∃ i < n, ¬D i ∧ D (i+1) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases h : D n
    · obtain ⟨j,hj,ht⟩ := ih h
      exact ⟨j,by omega,ht⟩
    · exact ⟨n,by omega,h,hn⟩

def point (w : Draw q (2^B)) (i : Fin q) : ℤ := (w i).val

theorem polynomial_count {F : (Fin q → ℤ) → ℚ} (hF : Individual F d)
    {v : Fin q → ℤ} (hv : ¬ Deep a (F v)) (B : ℕ) :
    (univ.filter (fun w : Draw q (2^B) => Deep (a+B*d*q) (F (point w)))).card * 2^B ≤
      Fintype.card (Draw q (2^B)) * (q*d) := by
  let bad := fun i => univ.filter (crossed F v B a d i)
  have hs : (univ.filter (fun w : Draw q (2^B) => Deep (a+B*d*q) (F (point w)))) ⊆
      univ.biUnion bad := by
    intro w hw
    have hd := (mem_filter.mp hw).2
    let D := fun n => Deep (a+B*d*n) (F (partialDraw v w n))
    have h0 : ¬D 0 := by simpa [D,partialDraw] using hv
    have hq : D q := by
      have e : partialDraw v w q = point w := by
        funext i
        simp [partialDraw,i.isLt,point]
      simpa only [D,e] using hd
    obtain ⟨i,hi,hj⟩ := transition D q h0 hq
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hcard := (card_le_card hs).trans card_biUnion_le
  refine le_trans (Nat.mul_le_mul_right _ hcard) ?_
  rw [sum_mul]
  have h := sum_le_sum (s := univ) (fun i _ => cross_count hF v B a i)
  simpa [bad,mul_left_comm] using h

theorem simultaneous {ι : Type} [Fintype ι] (F : ι → (Fin q → ℤ) → ℚ)
    (e A : ι → ℕ) (hF : ∀ i, Individual (F i) (e i)) (he : ∀ i, e i ≤ d)
    (hv : ∀ i, ∃ v, ¬ Deep (A i) (F i v)) (hvol : Fintype.card ι * (q*d) < 2^B) :
    ∃ w : Draw q (2^B), ∀ i, ¬ Deep (A i+B*e i*q) (F i (point w)) := by
  let bad := fun i => univ.filter (fun w : Draw q (2^B) =>
    Deep (A i+B*e i*q) (F i (point w)))
  have hc (i) : (bad i).card * 2^B ≤ Fintype.card (Draw q (2^B)) * (q*d) := by
    obtain ⟨v,hv⟩ := hv i
    exact (polynomial_count (hF i) hv B).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q (he i)))
  have hh : Fintype.card ι * (Fintype.card (Draw q (2^B)) * (q*d)) <
      Fintype.card (Draw q (2^B)) * 2^B := by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hvol (by simp [Draw])
  obtain ⟨w,hw⟩ := Walsh.avoid bad _ _ hc hh
  exact ⟨w,fun i h => hw i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end TensorLimits.Interpolation
