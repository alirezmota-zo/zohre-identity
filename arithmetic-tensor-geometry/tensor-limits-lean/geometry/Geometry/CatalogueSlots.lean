import Geometry.CatalogueData

/-! Dyadic disjoint slots with base-d digit addressing. Their union
omits index zero. A slot has the largest possible integral power side. -/
namespace TensorLimits.Catalogue
open TensorLimits.Lifts Finset

variable {n d : ℕ} {a : ℝ} {check : Test}

def pack (d : ℕ) : (m : ℕ) → Axis (Fin d) m ≃ Fin (d^m)
  | 0 => (finOneEquiv.symm).trans (finCongr (pow_zero _).symm)
  | m+1 => ((Equiv.prodCongr (Equiv.refl _) (pack d m)).trans finProdFinEquiv).trans
      (finCongr (pow_succ' _ _).symm)

def side (i : Fin n) := 2^(n-(i.val+1))
def copies (i : Fin n) (d : ℕ) := Nat.log d (side i)

theorem fits (i : Fin n) (d : ℕ) : d^(copies i d) ≤ side i :=
  Nat.pow_log_le_self d (by unfold side; positivity)

theorem room (i : Fin n) : side i + side i ≤ 2^n := by
  rw [side,← Nat.mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem disjoint {i j : Fin n} (h : i < j) : side j + side j ≤ side i := by
  rw [side,side,← Nat.mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Inside (i : Fin n) (d : ℕ) (x : Fin (2^n)) : Prop :=
  side i ≤ x.val ∧ x.val < side i + d^(copies i d)

instance (i : Fin n) (d : ℕ) (x : Fin (2^n)) : Decidable (Inside i d x) :=
  by unfold Inside; infer_instance

def place (i : Fin n) (d : ℕ) : Axis (Fin d) (copies i d) ↪ Fin (2^n) where
  toFun x := ⟨side i + (pack d _ x).val,by
    have := room i
    have := fits i d
    omega⟩
  inj' x y h := (pack d _).injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

def unpack (i : Fin n) (d : ℕ) (x : Fin (2^n)) (h : Inside i d x) :=
  (pack d (copies i d)).symm ⟨x.val-side i, by unfold Inside at h; omega⟩

theorem place_unpacked (i : Fin n) (d : ℕ) (x : Fin (2^n)) (h : Inside i d x) :
    place i d (unpack i d x h) = x := by
  apply Fin.ext
  simp [place,unpack,Nat.add_sub_of_le h.1]

theorem inside_place (i : Fin n) (d : ℕ) (x : Axis (Fin d) (copies i d)) :
    Inside i d (place i d x) := by
  simp [Inside,place]

theorem inside_iff (i : Fin n) (d : ℕ) (x : Fin (2^n)) :
    Inside i d x ↔ x ∈ Set.range (place i d) := by
  constructor
  · exact fun h => ⟨_,place_unpacked i d x h⟩
  · rintro ⟨y,rfl⟩
    exact inside_place _ _ _

theorem unique_slot {i j : Fin n} {x : Fin (2^n)} {c d : ℕ}
    (hi : Inside i c x) (hj : Inside j d x) : i = j := by
  have := fits i c
  have := fits j d
  unfold Inside at hi hj
  rcases lt_trichotomy i j with h|h|h
  · have := disjoint h
    omega
  · exact h
  · have := disjoint h
    omega

def block (i : Fin n) (s : Item) : Cube (Fin (2^n)) := fun x y z =>
  if h : Inside i s.1 x ∧ Inside i s.1 y ∧ Inside i s.1 z then
    power s.2 (copies i s.1) (unpack i s.1 x h.1)
      (unpack i s.1 y h.2.1) (unpack i s.1 z h.2.2)
  else 0

theorem block_recovers (i : Fin n) (s : Item) (x y z : Axis (Fin s.1) (copies i s.1)) :
    block i s (place i s.1 x) (place i s.1 y) (place i s.1 z) =
      power s.2 (copies i s.1) x y z := by
  have he (v : Axis (Fin s.1) (copies i s.1)) (h) :
      unpack i s.1 (place i s.1 v) h = v :=
    (place i s.1).injective (place_unpacked _ _ _ h)
  rw [block,dif_pos ⟨inside_place _ _ _,inside_place _ _ _,inside_place _ _ _⟩,he,he,he]

theorem block_extension (i : Fin n) (s : Item) [Nonempty (Axis (Fin s.1) (copies i s.1))] :
    block i s = extendByZero (place i s.1) (power s.2 (copies i s.1)) := by
  classical
  funext x y z
  by_cases hh : Inside i s.1 x ∧ Inside i s.1 y ∧ Inside i s.1 z
  · obtain ⟨u,rfl⟩ := (inside_iff _ _ _).mp hh.1
    obtain ⟨v,rfl⟩ := (inside_iff _ _ _).mp hh.2.1
    obtain ⟨w,rfl⟩ := (inside_iff _ _ _).mp hh.2.2
    rw [block_recovers,recover]
  · have hk : ¬ (x ∈ Set.range (place i s.1) ∧ y ∈ Set.range (place i s.1) ∧
        z ∈ Set.range (place i s.1)) := by simpa only [← inside_iff] using hh
    rw [block,dif_neg hh,extendByZero,if_neg hk]


def base (check : Test) (i : Fin n) : Item :=
  if (select check i.val).1 ≤ n+2 then select check i.val else zeroItem

def family (check : Test) (n : ℕ) : Cube (Fin (2^n)) :=
  fun x y z => ∑ i : Fin n, block i (base check i) x y z

theorem base_cert (hc : Correct check a) (i : Fin n) :
    Certified a (base check i) ∧ (base check i).1 ≤ n+2 := by
  unfold base
  split
  · exact ⟨selected hc _,by assumption⟩
  · exact ⟨zero_certified _,by simp [zeroItem]⟩

theorem block_off {i : Fin n} {s : Item} {x y z : Fin (2^n)}
    (hx : ¬Inside i s.1 x) : block i s x y z = 0 :=
  dif_neg (fun h => hx h.1)

theorem family_inside (check : Test) (i : Fin n) (x y z : Fin (2^n))
    (hx : Inside i (base check i).1 x) :
    family check n x y z = block i (base check i) x y z := by
  unfold family
  exact sum_eq_single i (fun j _ h => block_off fun h' => h (unique_slot h' hx))
    (fun h => (h (mem_univ _)).elim)

theorem family_binary (hc : Correct check a) (n : ℕ) : IsBinary (family check n) := by
  intro x y z
  by_cases h : ∃ i : Fin n, Inside i (base check i).1 x
  · obtain ⟨i,hi⟩ := h
    rw [family_inside _ i _ _ _ hi]
    unfold block
    split
    · exact binary_power (base_cert hc i).1.2.1 _ _ _ _
    · exact Or.inl rfl
  · exact Or.inl (sum_eq_zero fun i _ => block_off (fun hi => h ⟨i,hi⟩))

theorem family_recovers (check : Test) (i : Fin n) (s : Item) (he : base check i = s)
    (x y z : Axis (Fin s.1) (copies i s.1)) :
    family check n (place i s.1 x) (place i s.1 y) (place i s.1 z) =
      power s.2 (copies i s.1) x y z := by
  subst s
  rw [family_inside _ i _ _ _ (inside_place _ _ _),block_recovers]

theorem contains (hc : Correct check a) : ContainsCertificates (family check) a := by
  intro d P hd hb hr
  obtain ⟨j,hj⟩ := enumerated hc d P hd hb hr
  refine ⟨2^(j+1)*d,j+1+d,?_⟩
  intro n hn
  let i : Fin n := ⟨j,by omega⟩
  have hi : base check i = ⟨d,P⟩ := by
    unfold base
    change (if (select check j).1 ≤ n+2 then select check j else _) = _
    rw [hj,if_pos (by dsimp; omega)]
  have hx : d ≤ side i := by
    apply le_trans (Nat.lt_two_pow_self (n:=d)).le
    exact Nat.pow_le_pow_right (by decide) (by simp [i]; omega)
  refine ⟨copies i d,Nat.log_pos hd hx,?_,place i d,family_recovers check i ⟨d,P⟩ hi⟩
  have hl : side i < d^(copies i d+1) := Nat.lt_pow_succ_log_self hd _
  calc
    _ = 2^(j+1)*side i := by
      unfold side
      rw [← pow_add,show j+1+(n-(i.val+1)) = n by simp [i]; omega]
    _ ≤ 2^(j+1)*d^(copies i d+1) := Nat.mul_le_mul_left _ hl.le
    _ = _ := by rw [pow_succ' d,mul_assoc]
end TensorLimits.Catalogue
