import Geometry.ControlledTest
import Geometry.CatalogueSlots

/-! Disjoint linear embeddings on the first entries of each leg of
a dyadic slot. The slots are assembled in the rational CP model. -/
namespace TensorLimits.Controlled
open TensorLimits.Blocks TensorLimits.Persistence
open TensorLimits.Catalogue (Inside side copies fits room inside_place unique_slot)
open Finset
variable {n j : ℕ} {C : Blocks.Catalogue}

def extend (i : Fin n) (d : ℕ) : Linear (d^copies i d) (2^n) where
  map f x := if h : Inside i d x then
    f ⟨x.val-side i, by unfold Inside at h; omega⟩ else 0
  plus f g x := by split <;> simp
  smul a f x := by split <;> simp

def tile (C : Blocks.Catalogue) (i : Fin n) : Block C (2^n) :=
  let e := extend i (C i.val).d
  ⟨i.val,copies i (C i.val).d,⟨e,e,e⟩⟩

def piece (C : Blocks.Catalogue) (i : Fin n) : Cube (2^n) :=
  (tile C i).L.apply (tile C i).source

def layout (C : Blocks.Catalogue) (h : j ≤ n) :=
  (List.finRange j).map (fun i => tile C (i.castLE h))

def array (C : Blocks.Catalogue) (h : j ≤ n) := assemble (layout C h)

theorem eval_sum {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (F : α → Block C n) (x y z : Fin n) :
    assemble (l.map F) x y z = ∑ i ∈ l.toFinset, (F i).L.apply (F i).source x y z := by
  induction l with
  | nil => simp [assemble]
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,assemble,List.toFinset_cons,Finset.sum_insert (show i ∉ l.toFinset by simpa using hi),ih h]

theorem eval (C : Blocks.Catalogue) (h : j ≤ n) (x y z : Fin (2^n)) :
    array C h x y z = ∑ i : Fin j, piece C (i.castLE h) x y z := by
  unfold array layout
  rw [eval_sum _ (List.nodup_finRange j),show (List.finRange j).toFinset = univ by ext; simp]
  rfl

theorem outside {i : Fin n} {x y z : Fin (2^n)}
    (hx : ¬ Inside i (C i.val).d x) : piece C i x y z = 0 := by
  simp only [piece,tile,Image.apply,extend,dif_neg hx]

theorem one_slot (h : j ≤ n) (i : Fin j) (x y z : Fin (2^n))
    (hx : Inside (i.castLE h) (C i.val).d x) :
    array C h x y z = piece C (i.castLE h) x y z := by
  rw [eval]
  apply sum_eq_single i
  · intro k _ hk
    apply outside
    intro hy
    have ht := unique_slot hy hx
    exact hk (Fin.ext (congrArg (fun t : Fin n => t.val) ht))
  · intro he
    exact False.elim (he (mem_univ _))

theorem binary_power (B : Base) (hb : Binary B.S) (m : ℕ) : Binary (B.power m) := by
  induction m with
  | zero => exact fun _ _ _ => Or.inr rfl
  | succ m ih =>
    intro x y z
    simp only [Base.power]
    rcases ih (B.hi x) (B.hi y) (B.hi z) with hx|hx
    · exact Or.inl (by rw [hx,zero_mul])
    · rw [hx,one_mul]
      exact hb _ _ _

theorem binary_piece (C : Blocks.Catalogue) (hc : ∀ i, Eligible (C i)) (i : Fin n) :
    Binary (piece C i) := by
  intro x y z
  simp only [piece,tile,Image.apply,extend,Block.source]
  split
  · split
    · split
      · exact binary_power _ (hc i.val).1 _ _ _ _
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem binary_array (C : Blocks.Catalogue) (hc : ∀ i, Eligible (C i)) (h : j ≤ n) :
    Binary (array C h) := by
  intro x y z
  by_cases hx : ∃ i : Fin j, Inside (i.castLE h) (C i.val).d x
  · obtain ⟨i,hi⟩ := hx
    rw [one_slot h i x y z hi]
    exact binary_piece _ hc _ _ _ _
  · rw [eval]
    exact Or.inl (sum_eq_zero fun i _ => outside fun hi => hx ⟨i,hi⟩)

def embed (i : Fin n) (d : ℕ) : Fin (d^copies i d) ↪ Fin (2^n) where
  toFun x := ⟨side i + x.val,by have := room i; have := fits i d; omega⟩
  inj' x y h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem embed_inside (i : Fin n) (d : ℕ) (x : Fin (d^copies i d)) :
    Inside i d (embed i d x) := by simp [Inside,embed]

theorem extended (i : Fin n) (d : ℕ) (f : Fin (d^copies i d) → ℚ)
    (x : Fin (d^copies i d)) : (extend i d).map f (embed i d x) = f x := by
  simp only [extend,dif_pos (embed_inside i d x)]
  congr 1
  apply Fin.ext
  simp [embed]

theorem placed (C : Blocks.Catalogue) (h : j ≤ n) (i : Fin j) :
    ∃ P : Subarray ((C i.val).d ^ copies (i.castLE h) (C i.val).d) (2^n),
      restrict P (array C h) = (C i.val).power (copies (i.castLE h) (C i.val).d) := by
  let e := embed (i.castLE h) (C i.val).d
  have hm := fits (i.castLE h) (C i.val).d
  have hr := room (i.castLE h)
  refine ⟨⟨by omega,e,e,e,e.injective,e.injective,e.injective⟩,?_⟩
  funext x y z
  change array C h (e x) (e y) (e z) = _
  rw [one_slot h i _ _ _ (embed_inside _ _ _)]
  simp only [piece,tile,Block.source,Image.apply,e,Fin.val_castLE,extended]

theorem full (C : Blocks.Catalogue) (hc : ∀ B, Eligible B → ∃ i, C i = B)
    (s : ℕ → ℕ) (hs : ∀ n, s n ≤ n) (hg : ∀ j, 0 < j → ∃ n₀, ∀ n ≥ n₀, j ≤ s n) :
    FullSlots (fun n => array C (hs n)) := by
  intro B hb
  obtain ⟨k,rfl⟩ := hc B hb
  obtain ⟨m,hm⟩ := hg (k+1) (by omega)
  refine ⟨k+1,m,?_⟩
  intro n hn
  let i : Fin (s n) := ⟨k,hm n hn⟩
  let t := i.castLE (hs n)
  have he : 2^(k+1)*side t = 2^n := by
    unfold side
    have := (hm n hn).trans (hs n)
    rw [← pow_add,show k+1+(n-(t.val+1)) = n by change k+1+(n-(k+1)) = n; omega]
  have hh := Nat.lt_pow_succ_log_self (C k).two (side t)
  refine ⟨copies t (C k).d,(Nat.mul_le_mul_left _ (fits t _)).trans he.le,?_,placed C _ i⟩
  rw [← he]
  exact Nat.mul_lt_mul_of_pos_left hh (by positivity)

def family (n : ℕ) : Cube (2^n) := array listBase (stage_le n)

theorem binary (n : ℕ) : Binary (family n) := binary_array _ valid _

theorem full_slots (upper : Extremal.UniversalUpper) : FullSlots family :=
  full listBase complete stage stage_le (fun _ hj => stage_large upper hj)

theorem finite_bound (n : ℕ) (h : 0 < stage n) :
    rank (family n)^v (stage n) ≤
      n^v (stage n) * ((2^n)^u (stage n)*(cap n (stage n)*cap n (stage n))^v (stage n)) := by
  unfold family array
  apply controlled_catalogue _ (by unfold v; positivity)
  · simpa [layout] using stage_le n
  · intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    refine ⟨?_,sound (ready n i.val i.isLt)⟩
    exact (fits _ _).trans (by unfold side; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

end TensorLimits.Controlled
