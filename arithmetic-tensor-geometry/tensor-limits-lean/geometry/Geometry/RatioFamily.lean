import Geometry.RatioTest
import Mathlib.Data.Fintype.Card

/-! Products of ratio tests for Lemma 7.2. The denominator of each test is
independent of the target value. This gives a single nonzero normalising
factor at each evaluation point, valid for all the separating polynomials. -/
namespace TensorLimits.RatioFamily

open TensorLimits.LocalRatios TensorLimits.RatioDegree TensorLimits.Depth
variable {I J X : Type} {p d a : Nat}

private theorem combine (hp : LocalRatios.Prime (p : Int))
    (f : J → Pair I)
    (test : ∀ j, ∃ den : Poly I, ∀ x : Rat, ∃ num : Poly I,
      let q : Pair I := ⟨num,den⟩
      q.Bound d ∧ ∀ (z : I → Rat) (y : Rat), (f j).At z y →
        ∃ t, q.At z t ∧ Integral (p:Int) t ∧ (y=x → Cong (p:Int) 1 t 1) ∧
          (¬ (Integral (p:Int) x → Integral (p:Int) y ∧ Cong (p:Int) a x y) →
            Cong (p:Int) 1 t 0))
    (z : X → I → Rat) (v : X → J → Rat)
    (hv : ∀ x j, (f j).At (z x) (v x j)) (l : List J) :
    ∃ F : X → Poly I, (∀ x, (F x).wdeg (fun _ => 1) ≤ l.length*d) ∧
      ∀ y, ∃ c : Rat, c ≠ 0 ∧ ∀ x, ∃ t, (F x).eval (z y) = t*c ∧
        Integral (p:Int) t ∧ (x=y → Cong (p:Int) 1 t 1) ∧
        (¬ (∀ j ∈ l, Integral (p:Int) (v x j) →
          Integral (p:Int) (v y j) ∧ Cong (p:Int) a (v x j) (v y j)) →
            Cong (p:Int) 1 t 0) := by
  induction l with
  | nil =>
    refine ⟨fun _ => .c 1,fun _ => Nat.zero_le _,fun _ =>
      ⟨1,by decide,fun _ => ⟨1,?_,Integral.one hp,fun _ => Cong.refl hp _ _,?_⟩⟩⟩
    · exact (Rat.one_mul _).symm
    · exact fun h => False.elim (h (by simp))
  | cons j l ih =>
    obtain ⟨F,hF,hc⟩ := ih
    obtain ⟨den,hn⟩ := test j
    let num := fun x => Classical.choose (hn (v x j))
    have hn' := fun x => Classical.choose_spec (hn (v x j))
    refine ⟨fun x => .mul (num x) (F x),?_,?_⟩
    · intro x
      simp only [Poly.wdeg,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*d)]
      exact Nat.add_le_add (hn' x).1.1 (hF x)
    intro y
    obtain ⟨c,hc',ht⟩ := hc y
    have hden : den.eval (z y) ≠ 0 := by
      obtain ⟨_,hg,_⟩ := (hn' y).2 (z y) (v y j) (hv y j)
      exact hg.1
    refine ⟨den.eval (z y)*c,mul_nonzero hden hc',?_⟩
    intro x
    obtain ⟨u,hu,hi,he,hz⟩ := (hn' x).2 (z y) (v y j) (hv y j)
    obtain ⟨t,ht',hit,het,hzt⟩ := ht x
    refine ⟨u*t,?_,hi.mul hp hit,?_,?_⟩
    · have hu' : (num x).eval (z y) = u * den.eval (z y) := hu.2
      rw [Poly.eval,hu',ht']
      grind
    · intro hxy
      have h := (he (congrArg (fun b => v b j) hxy.symm)).scale hp hit
      rw [Rat.one_mul] at h
      exact h.trans hp (het hxy)
    · intro hbad
      by_cases h : Integral (p:Int) (v x j) →
          Integral (p:Int) (v y j) ∧ Cong (p:Int) a (v x j) (v y j)
      · have ht0 := hzt (fun hs => hbad (List.forall_mem_cons.mpr ⟨h,hs⟩))
        have h0 := ht0.scale hp hi
        rwa [Rat.zero_mul,Rat.mul_comm] at h0
      · have h0 := (hz h).scale hp hit
        rwa [Rat.zero_mul] at h0

/-- A polynomial for each target word. Dividing its evaluations by the
common column factors gives the identity matrix modulo the prime. -/
theorem separate [Fintype J] [DecidableEq X]
    (hp : LocalRatios.Prime (p:Int))
    (f : J → Pair I) (hf : ∀ j, (f j).Bound d)
    (z : X → I → Rat) (v : X → J → Rat)
    (hv : ∀ x j, (f j).At (z x) (v x j))
    (hi : ∀ x y : X, (∀ j, Integral (p:Int) (v x j) →
      Integral (p:Int) (v y j) ∧ Cong (p:Int) a (v x j) (v y j)) → x = y) :
    ∃ F : X → Poly I, (∀ x, (F x).wdeg (fun _ => 1) ≤
      Fintype.card J * ((a+1)*(2*d*p^a)*p)) ∧
      ∀ y, ∃ c : Rat, c ≠ 0 ∧ ∀ x, Integral (p:Int) ((F x).eval (z y) / c) ∧
        Cong (p:Int) 1 ((F x).eval (z y) / c) (if x = y then 1 else 0) := by
  obtain ⟨F,hF,hc⟩ := combine hp f (fun j => RatioTest.separate hp (hf j) a)
    z v hv Finset.univ.toList
  refine ⟨F,?_,?_⟩
  · simpa using hF
  intro y
  obtain ⟨c,hne,ht⟩ := hc y
  refine ⟨c,hne,?_⟩
  intro x
  obtain ⟨t,ht',hit,het,hzt⟩ := ht x
  rw [ht',Rat.mul_div_cancel hne]
  refine ⟨hit,?_⟩
  split
  · exact het ‹x = y›
  · exact hzt (fun h => ‹x ≠ y› (hi x y (fun j => h j (by simp))))

end TensorLimits.RatioFamily
