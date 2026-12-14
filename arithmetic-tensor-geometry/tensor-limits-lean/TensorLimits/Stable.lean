import TensorLimits.Refined

/-! Stability of the compiled polynomial under bounded edge records.
The list includes all legal root trees so the same lower bound applies
to the through-minimiser of every marked vertex. -/
namespace TensorLimits.Records
open TensorLimits.Depth TensorLimits.Rounding
open scoped Classical

variable {V E I : Type} {g : Graph V E I} {Ts : List (Tree E I)}

theorem through_bound (P : Profile g) {r : Nat} (hp : Bounded P Ts r)
    (hall : ∀ s, Good g g.root s → s ∈ Ts) (v : V) (hv : 0 ≤ P.t v) :
    P.t v ≤ (r : Int) := by
  obtain ⟨s,hs,hl,hm,_⟩ := P.attained v hv
  have := hp s (hall s hs) hl
  omega

theorem stable_root (P Q : Profile g) (r : Nat)
    (hp : Bounded P Ts r) (hq : Bounded Q Ts r)
    (hall : ∀ s, Good g g.root s → s ∈ Ts) (hs : Shared P Q)
    (hm : ∀ v, 0 ≤ P.t v → P.m v % ((r:Int)+1) = Q.m v % ((r:Int)+1))
    (ha : 0 ≤ P.t g.root) : P.m g.root = Q.m g.root := by
  have hb := (hs _).mp ha
  have h₁ := through_bound P hp hall _ ha
  have h₂ := through_bound Q hq hall _ hb
  have h₃ := root_minimum P ha
  have h₄ := root_minimum Q hb
  have h : (P.m g.root + r) % ((r:Int)+1) = (Q.m g.root + r) % ((r:Int)+1) := by
    rw [Int.add_emod, Int.add_emod (Q.m g.root), hm _ ha]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

theorem stable_reconstruct (P Q : Profile g) (r : Nat)
    (hp : Bounded P Ts r) (hq : Bounded Q Ts r)
    (hall : ∀ s, Good g g.root s → s ∈ Ts) (hs : Shared P Q)
    (hm : ∀ v, 0 ≤ P.t v → P.m v % ((r:Int)+1) = Q.m v % ((r:Int)+1))
    (he : ∀ e, Enabled P e → edgeSlack P e ≤ (r:Int) → edgeSlack P e = edgeSlack Q e)
    {s : Tree E I} (ht : Good g g.root s) (hl : Alive g P.live s)
    (hn : mass (weight g P.m) s ≤ 0) :
    Alive g Q.live s ∧ mass (weight g P.m) s = mass (weight g Q.m) s := by
  have ha (a : Sum E I) (h : a ∈ s) : 0 ≤ P.t (node g a) := by
    have := through_vertex P ht hl h
    omega
  obtain ⟨a,h₁,h₂⟩ := ht.root
  have hr := ha a h₁
  rw [h₂] at hr
  refine ⟨fun i hi => active_live Q _ ((hs _).mp (ha i hi)),?_⟩
  rw [telescope P ht, telescope Q ht, stable_root P Q r hp hq hall hs hm hr]
  apply congrArg
  apply mass_congr
  intro i hi
  cases i with
  | inr => rfl
  | inl e =>
    have h₃ := through_kids P e ht hl hi
    have h₄ := delta_le P e ht hl hi hn
    have h₅ : P.t (g.src e) ≤ (r:Int) := through_bound P hp hall _ (ha _ hi)
    apply he e (by unfold Enabled; omega)
    unfold delta at h₄
    unfold edgeSlack
    omega

theorem stable_compile (P Q : Profile g) (r : Nat)
    (hp : Bounded P Ts r) (hq : Bounded Q Ts r)
    (ht : ∀ s ∈ Ts, Good g g.root s)
    (hall : ∀ s, Good g g.root s → s ∈ Ts)
    (hs : Shared P Q)
    (hm : ∀ v, 0 ≤ P.t v → P.m v % ((r:Int)+1) = Q.m v % ((r:Int)+1))
    (he : ∀ e, Enabled P e → edgeSlack P e ≤ (r:Int) → edgeSlack P e = edgeSlack Q e)
    (hf : ∀ e, Enabled Q e → edgeSlack Q e ≤ (r:Int) → edgeSlack Q e = edgeSlack P e)
    (u : Tree E I → Rat) : compile P Ts u = compile Q Ts u := by
  have peq (s : Tree E I) (h : Good g g.root s) : piece P u s = piece Q u s := by
    unfold piece
    split
    next ha =>
      obtain ⟨hl,hw⟩ := stable_reconstruct P Q r hp hq hall hs hm he h ha.1 ha.2
      rw [if_pos ⟨hl,hw ▸ ha.2⟩,hw]
    next ha =>
      split
      next hb =>
        obtain ⟨hl,hw⟩ := stable_reconstruct Q P r hq hp hall (fun v => (hs v).symm)
          (fun v hv => (hm v ((hs v).mpr hv)).symm) hf h hb.1 hb.2
        exact (ha ⟨hl,hw ▸ hb.2⟩).elim
      next => rfl
  have aux (l : List (Tree E I)) (h : ∀ s ∈ l, Good g g.root s) :
      psum (piece P u) l = psum (piece Q u) l := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [psum,psum,peq s (h s (by simp)),ih (fun t h' => h _ (by simp [h']))]
  exact aux Ts ht

/-- Exhaustiveness is automatic for the actual expansion list of a DAG. -/
theorem stable_expansions (G : DAG g) (P Q : Profile g) (r : Nat)
    (hp : Bounded P (expansions G) r) (hq : Bounded Q (expansions G) r)
    (hs : Shared P Q)
    (hm : ∀ v, 0 ≤ P.t v → P.m v % ((r:Int)+1) = Q.m v % ((r:Int)+1))
    (he : ∀ e, Enabled P e → edgeSlack P e ≤ (r:Int) → edgeSlack P e = edgeSlack Q e)
    (hf : ∀ e, Enabled Q e → edgeSlack Q e ≤ (r:Int) → edgeSlack Q e = edgeSlack P e)
    (u : Tree E I → Rat) :
    compile P (expansions G) u = compile Q (expansions G) u :=
  stable_compile P Q r hp hq (expansions_good G) (fun s => (expansions_iff G s).mpr)
    hs hm he hf u

end TensorLimits.Records
