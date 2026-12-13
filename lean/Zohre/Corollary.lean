import Zohre.Weights

/-!
The rational cancellation in the two families is unconditional.
The last two theorems have an explicit joint algebraic-independence
hypothesis over the algebraic numbers. Neither uses RH.
-/
open Complex
open scoped ComplexOrder
noncomputable section
namespace Zohre
open Laurent Families

lemma deg_axis (v : E) (k : ℕ) : deg (axis (2*(k:ℤ)+3)) v = (v (some k):ℤ) := by
  change ∑ i ∈ v.support, (v i:ℤ)*axis (2*(k:ℤ)+3) i = _
  rw [Finset.sum_eq_single (some k)]
  · simp [axis]
  · intro i _ hi
    cases i with
    | none => simp [axis]
    | some j =>
      have h : j ≠ k := by simpa using hi
      simp [axis,show 2*(j:ℤ)+3 ≠ 2*k+3 by omega]
  · intro hi
    simp [Finsupp.notMem_support_iff.mp hi]

lemma grades_determine (v w : E) (h : deg wt v = deg wt w)
    (he : ∀ j, deg (axis j) v = deg (axis j) w) : v = w := by
  have hs (k : ℕ) : v (some k) = w (some k) := by
    have t := he (2*(k:ℤ)+3)
    rw [deg_axis,deg_axis] at t
    exact_mod_cast t
  have key : v + Finsupp.single none (w none) = w + Finsupp.single none (v none) := by
    ext i
    cases i with
    | none => simp [add_comm]
    | some k => simp [hs]
  have hd (n : ℕ) : deg wt (Finsupp.single none n) = (n:ℤ)*2 := by
    change (Finsupp.single none n : E).sum (fun i r => (r:ℤ)*wt i) = _
    simp [wt]
  have hh := congrArg (deg wt) key
  rw [map_add,map_add,hd,hd,h] at hh
  ext i
  cases i with
  | none => omega
  | some k => exact hs k

variable {a b c n : ℕ}

theorem weights_iff (h : Progression a b c n) (u v : ℤ) :
    (∀ g : Gr, u*pg n g + v*wg a b c g = 0) ↔ Relation a b c n u v := by
  have hn : 2 ≤ n := by exact_mod_cast h.index
  constructor
  · intro r
    exact ⟨by simpa only [pg_wt hn,wg_wt h] using r wt,
      fun j => by simpa only [pg_axis hn,wg_axis h] using r (axis j)⟩
  intro hr
  obtain ⟨A,B,_,_,_,e⟩ := p_grade n hn
  obtain ⟨C,D,_,_,_,f⟩ := w_grade h
  let U := u.toNat • A + (-u).toNat • B + v.toNat • C + (-v).toNat • D
  let V := u.toNat • B + (-u).toNat • A + v.toNat • D + (-v).toNat • C
  have w (g : Gr) : deg g U - deg g V = u*pg n g + v*wg a b c g := by
    simp only [U,V,map_add,map_nsmul,nsmul_eq_mul,← e,← f]
    have hu : (u.toNat:ℤ)-(-u).toNat = u := by omega
    have hv : (v.toNat:ℤ)-(-v).toNat = v := by omega
    linear_combination (deg g A - deg g B)*hu + (deg g C - deg g D)*hv
  have t : U = V := by
    apply grades_determine
    · apply sub_eq_zero.mp
      rw [w,pg_wt hn,wg_wt h,hr.1]
    · intro j
      apply sub_eq_zero.mp
      rw [w,pg_axis hn,wg_axis h,hr.2]
  intro g
  rw [← w,t,sub_self]

theorem rational_family (h : Progression a b c n) (e : ℕ)
    (hc : (e=2 ∧ First a b c n) ∨ (e=1 ∧ Second a b c n)) :
    ∃ r : ℚ, 0 < r ∧ pr n ^ e * wr a b = (r:ℝ) := by
  have hn : 2 ≤ n := by exact_mod_cast h.index
  have rel : Relation a b c n e 1 := (classify h e).mpr (by exact_mod_cast hc)
  have hd := (weights_iff h e 1).mpr rel
  have grade := ((p_grade n hn).pow e).mul (w_grade h)
  obtain ⟨r,hr⟩ := grade.rational (fun g => by simpa only [one_mul] using hd g)
  have hpos : 0 < (r:ℂ) := by
    rw [← hr,pr_eq n hn,wr_eq h]
    exact mul_pos (pow_pos (ppos n hn) e) (wpos a b c)
  have hr0 : 0 < (r:ℝ) := Complex.zero_lt_real.mp (by simpa using hpos)
  exact ⟨r,by exact_mod_cast hr0,by exact_mod_cast hr⟩

lemma transcendental_grade (hx : AlgebraicIndependent K x) {z : ℂ} {G : Gr → ℤ}
    (hy : Grade z G) (hne : G wt ≠ 0) : Transcendental K z := by
  have e : AlgebraicIndependent K (fun _ : Unit => z) := by
    apply lift_independence hx _ (fun _ => G) (fun _ => hy)
    intro d e h
    have t : (d ():ℤ)*G wt = (e ():ℤ)*G wt := by simpa using h wt
    apply Finsupp.ext
    intro i
    cases i
    exact_mod_cast mul_right_cancel₀ hne t
  exact (algebraicIndependent_singleton_iff ()).mp e

theorem transcendence (h : Progression a b c n) (hx : AlgebraicIndependent K x) :
    Transcendental K (pr n:ℂ) ∧ Transcendental K (wr a b:ℂ) := by
  have hn : 2 ≤ n := by exact_mod_cast h.index
  constructor
  · apply transcendental_grade hx (p_grade n hn)
    rw [pg_wt hn,pw]; split <;> decide
  · apply transcendental_grade hx (w_grade h)
    rw [wg_wt h]; exact (weight_neg h).ne

theorem pair_independence (h : Progression a b c n) (hx : AlgebraicIndependent K x)
    (hf : ¬First a b c n) (hs : ¬Second a b c n) :
    AlgebraicIndependent K (fun i : Bool => if i then (pr n:ℂ) else (wr a b:ℂ)) := by
  have hn : 2 ≤ n := by exact_mod_cast h.index
  apply lift_independence hx _ (fun i => if i then pg n else wg a b c)
  · intro i
    cases i
    · exact w_grade h
    · exact p_grade n hn
  intro d e H
  have hr : Relation a b c n ((d true:ℤ)-e true) ((d false:ℤ)-e false) := by
    apply (weights_iff h _ _).mp
    intro g
    have hu := H g
    simp only [Fintype.sum_bool,Bool.false_eq_true,ite_true,ite_false] at hu
    linear_combination hu
  obtain ⟨u,v⟩ := Families.independent h hf hs hr
  ext i
  cases i <;> omega

end Zohre
