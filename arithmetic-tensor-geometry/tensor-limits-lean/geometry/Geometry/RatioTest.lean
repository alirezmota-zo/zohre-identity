import TensorLimits.RatioDegree

/-! Residue indicators for Lemma 7.2. We multiply the factors for the
nonzero residues after a translation of the input. Each denominator is
independent of the translation. -/
namespace TensorLimits.RatioTest

open TensorLimits.LocalRatios TensorLimits.RatioDegree TensorLimits.Depth

variable {I : Type} {p d : Nat} {f : Pair I}

private theorem norm_exists (hp : Prime (p : Int)) :
    ∃ l : List Nat, l.length ≤ p ∧ ∃ u : Rat, Integral p u ∧ roots 0 l * u = 1 ∧
      ∀ w : Rat, Integral p w → ¬ Cong p 1 w 0 → Cong p 1 (roots w l * u) 0 := by
  let l := (List.range (p : Int).toNat).erase 0
  have h0 : 0 ∈ List.range (p : Int).toNat := List.mem_range.mpr (by have := hp.gt; omega)
  have hu : LocalRatios.Unit p (roots 0 l) := by
    apply roots_unit hp
    intro i hi h
    have e : 0 = i := Cong.unique_digit hp h0 (List.mem_of_mem_erase hi)
      (by simpa using h)
    subst i
    exact List.nodup_range.not_mem_erase hi
  obtain ⟨u,hu,he⟩ := hu
  have hl : l.length ≤ p := by
    unfold l
    rw [List.length_erase_of_mem h0,List.length_range]; omega
  refine ⟨l,hl,u,hu,he,?_⟩
  intro w hw hn
  obtain ⟨i,hi,hwi⟩ := hw.residue hp
  have hne : i ≠ 0 := by
    intro h
    apply hn
    simpa [h] using hwi
  have hil : i ∈ l := (List.mem_erase_of_ne hne).mpr hi
  obtain ⟨t,ht,ht'⟩ := hwi
  refine ⟨t * roots w (l.erase i) * u,(ht.mul hp (roots_local hp hw _)).mul hp hu,?_⟩
  rw [roots_perm w (List.perm_cons_erase hil),roots,ht']
  grind

private def shift (g : Pair I) (x : Rat) : Pair I :=
  ⟨.add g.num (.mul (.c (-x)) g.den),g.den⟩

private theorem shift_bound (hf : f.Bound d) (x : Rat) :
    (shift f x).Bound d := by
  simp only [shift,Pair.Bound,Poly.wdeg] at *
  omega

private theorem shift_at {z : I → Rat} {y : Rat} (ha : f.At z y) (x : Rat) :
    (shift f x).At z (y-x) := by
  refine ⟨ha.1,?_⟩
  simp only [shift,Poly.eval,ha.2]
  grind

private theorem shift_den (f : Pair I) (x : Rat) (l : List Nat) :
    ((shift f x).product l).den = (f.product l).den := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [Pair.product,ih]
    rfl

private theorem single (hp : Prime (p : Int)) (hf : f.Bound d) :
    ∃ den : Poly I, ∀ x : Rat, Integral p x → ∃ num : Poly I,
      let q : Pair I := ⟨num,den⟩
      q.Bound (d*p) ∧ ∀ (z : I → Rat) (y : Rat), f.At z y → Integral p y →
        ∃ t, q.At z t ∧ Integral p t ∧ (y=x → Cong p 1 t 1) ∧
          (¬ Cong p 1 x y → Cong p 1 t 0) := by
  obtain ⟨l,hl,u,hu,he,hzero⟩ := norm_exists hp
  refine ⟨(f.product l).den,?_⟩
  intro x hx
  refine ⟨.mul ((shift f x).product l).num (.c u),?_⟩
  dsimp only
  rw [← shift_den f x l]
  constructor
  · have hb := product_bound (shift_bound hf x) l
    have hm := Nat.mul_le_mul_left d hl
    simp only [Pair.Bound,Poly.wdeg] at *
    omega
  intro z y hy hiy
  have hat := product_at (shift_at hy x) l
  refine ⟨roots (y-x) l * u,⟨hat.1,?_⟩,(roots_local hp (hiy.sub hp hx) _).mul hp hu,?_,?_⟩
  · simp only [Poly.eval,hat.2]
    grind
  · intro h
    rw [h,show x - x = 0 by grind, he]
    exact Cong.refl hp _ _
  · intro h
    apply hzero _ (hiy.sub hp hx)
    rintro ⟨t,ht,h'⟩
    exact h (Cong.symm ⟨t,ht,by grind⟩)

private def agrees (p : Int) (a : Nat) (x y : Rat) :=
  Cong p 1 (gate p x) (gate p y) ∧
    ∀ i < a, Cong p 1 (digit p (code p x) i) (digit p (code p y) i)

private theorem all_tests (hp : Prime (p : Int)) (hf : f.Bound d) (a : Nat) :
    ∃ den : Poly I, ∀ x : Rat, ∃ num : Poly I, let q : Pair I := ⟨num,den⟩
      q.Bound ((a+1)*(2*d*p^a)*p) ∧ ∀ (z : I → Rat) (y : Rat), f.At z y →
        ∃ t, q.At z t ∧ Integral p t ∧ (y=x → Cong p 1 t 1) ∧
          (¬ agrees p a x y → Cong p 1 t 0) := by
  induction a with
  | zero =>
    obtain ⟨den,hden⟩ := single hp (test_bound p hf).1
    refine ⟨den,?_⟩
    intro x
    obtain ⟨num,hb,hn⟩ := hden _ (maps_integral hp x).1
    refine ⟨num,by simpa only [Nat.zero_add,Nat.one_mul,Nat.pow_zero,Nat.mul_one] using hb,?_⟩
    intro z y hy
    obtain ⟨t,ht,hi,h1,h0⟩ := hn z _ (test_at hp hy).1 (maps_integral hp y).1
    exact ⟨t,ht,hi,fun h => h1 (by rw [h]),fun h => h0 (fun c => h ⟨c,fun _ h => by omega⟩)⟩
  | succ a ih =>
    obtain ⟨D,hD⟩ := ih
    have hb := extract_bound (p : Int) (test_bound p hf).2 a
    rw [Int.toNat_natCast] at hb
    obtain ⟨E,hE⟩ := single hp hb
    refine ⟨.mul D E,?_⟩
    intro x
    obtain ⟨N,hN,H⟩ := hD x
    obtain ⟨M,hM,G⟩ := hE _ (digit_integral hp (maps_integral hp x).2 a)
    refine ⟨.mul N M,?_,?_⟩
    · have hl : (a+1)*(2*d*p^a)*p+(2*d*p^a)*p ≤ (a+1+1)*(2*d*p^(a+1))*p := by
        rw [← Nat.add_mul,← Nat.succ_mul]
        have hpos : 0 < p := by have := hp.gt; omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega))))
      exact ⟨Nat.le_trans (Nat.add_le_add hN.1 hM.1) hl,Nat.le_trans (Nat.add_le_add hN.2 hM.2) hl⟩
    intro z y hy
    obtain ⟨u,hu,hiu,h1u,h0u⟩ := H z y hy
    obtain ⟨v,hv,hiv,h1v,h0v⟩ := G z _ (extract_at hp (test_at hp hy).2 a)
      (digit_integral hp (maps_integral hp y).2 a)
    refine ⟨u*v,⟨mul_nonzero hu.1 hv.1,?_⟩,hiu.mul hp hiv,?_,?_⟩
    · simp only [Poly.eval,hu.2,hv.2]
      grind
    · intro h
      have hc := (h1u h).scale hp hiv
      rw [Rat.one_mul] at hc
      exact hc.trans hp (h1v (by rw [h]))
    · intro hh
      by_cases ha : agrees p a x y
      · have hz : ¬ Cong p 1 (digit p (code p x) a) (digit p (code p y) a) := by
          intro h
          apply hh
          refine ⟨ha.1,?_⟩
          intro i hi
          by_cases he : i = a
          · rw [he]; exact h
          · exact ha.2 i (by omega)
        have hc := (h0v hz).scale hp hiu
        rw [Rat.zero_mul, Rat.mul_comm v u] at hc
        exact hc
      · have hc := (h0u ha).scale hp hiv
        rw [Rat.zero_mul] at hc
        exact hc

/-- Shared denominator for all target values. The quotient is local at p,
equals one modulo p at the target, and vanishes modulo p whenever a local
target is replaced by a nonlocal or incongruent value. -/
theorem separate (hp : Prime (p : Int)) (hf : f.Bound d) (a : Nat) :
    ∃ den : Poly I, ∀ x : Rat, ∃ num : Poly I, let q : Pair I := ⟨num,den⟩
      q.Bound ((a+1)*(2*d*p^a)*p) ∧ ∀ (z : I → Rat) (y : Rat), f.At z y →
        ∃ t, q.At z t ∧ Integral p t ∧ (y=x → Cong p 1 t 1) ∧
          (¬ (Integral p x → Integral p y ∧ Cong p a x y) → Cong p 1 t 0) := by
  obtain ⟨D,hD⟩ := all_tests hp hf a
  refine ⟨D,?_⟩
  intro x
  obtain ⟨N,hN,hn⟩ := hD x
  refine ⟨N,hN,?_⟩
  intro z y hy
  obtain ⟨t,ht,hi,h1,h0⟩ := hn z y hy
  refine ⟨t,ht,hi,h1,?_⟩
  intro hh
  apply h0
  intro h
  have hr := recover_ratio_digits hp a h.1 h.2
  exact hh (fun hx => ⟨hr.1.mp hx,hr.2 hx⟩)

end TensorLimits.RatioTest
