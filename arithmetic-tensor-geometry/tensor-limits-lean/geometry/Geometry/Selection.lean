import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Sort
import TensorLimits.Obstruction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Short witnesses and finite selection in Section 4

Directly searching for a ternary kernel vector avoids lattice reduction.
This gives an existence proof and a finite search, at the cost of searching
a space exponential in the number of columns of the matrix.
-/
namespace TensorLimits.Selection
open Obstruction
open Finset

variable {m d j s b q L : ℕ} {f : Form} {x z : Vec}

def bump (i : ℕ) (x : Vec) : Vec := fun j => if j = i then x j + 1 else x j

theorem line_bump_absent (x z : Vec) {i : ℕ} {u : List ℕ} (hi : i ∉ u) (k : ℕ) :
    line (bump i x) z u k = line x z u k := by
  induction u generalizing k with
  | nil => rfl
  | cons j u ih =>
    have hji : j ≠ i := by intro he; apply hi; simp [he]
    have ht : i ∉ u := by intro he; apply hi; simp [he]
    cases k <;> simp only [line,bump,if_neg hji,ih ht]

theorem line_bump_present (x z : Vec) {i : ℕ} {u : List ℕ}
    (hu : u.Nodup) (hi : i ∈ u) (k : ℕ) :
    line (bump i x) z u k = line x z u k + line x z (u.erase i) k := by
  induction u generalizing k with
  | nil => simp at hi
  | cons j u ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hu
    rcases List.mem_cons.mp hi with h | h
    · subst j
      have he := line_bump_absent x z hne
      cases k <;> simp [line,bump,he] <;> ring
    · have hji : j ≠ i := by intro e; exact hne (e.symm ▸ h)
      cases k <;> simp [line, bump, hji, ih ht h] <;> ring

theorem coeff_bump (hf : sf m f) (x z : Vec) (i k : ℕ) :
    coeff (bump i x) z f k = coeff x z f k + coeff x z (deriv i f) k := by
  induction f with
  | nil => simp [coeff,deriv]
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have hn : u.Nodup := (hf _ List.mem_cons_self).1
    have ht : sf m f := fun t h => hf t (List.mem_cons_of_mem _ h)
    by_cases hi : i ∈ u
    · rw [coeff, coeff, deriv, if_pos hi, coeff, line_bump_present _ _ hn hi, ih ht]
      ring
    · rw [coeff, coeff, deriv, if_neg hi, line_bump_absent _ _ hi, ih ht]
      ring

theorem low_deriv (hf : sf m f) (hl : lowDegree f z s) (i : ℕ) :
    lowDegree (deriv i f) z s := by
  intro x k hk
  have h := coeff_bump hf x z i k
  rw [hl _ _ hk, hl _ _ hk, zero_add] at h
  exact h.symm

theorem mass_deriv (i : ℕ) (f : Form) : mass (deriv i f) ≤ mass f := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    rw [deriv,mass]
    split
    · rw [mass]; omega
    · omega

/-- No assumption about the projected images is needed when the short
kernel element itself is available. -/
theorem project_short (hf : hom d f) (hs : sf m f) (hl : lowDegree f z s)
    (hw : mass f ≤ 2^m) (h : ℕ) {P : Form → Prop} (x : Vec)
    (hP : ∀ u, hom (d-h) u → sf m u → lowDegree u z s → mass u ≤ 2^m → P u) :
    projected P m x h f := by
  induction h generalizing d f with
  | zero => exact SpanAt.gen f (hP f hf hs hl hw)
  | succ h ih =>
    intro i _
    obtain ⟨hd,hs'⟩ := deriv_valid hf hs i
    apply ih hd hs' (low_deriv hs hl i) ((mass_deriv i f).trans hw)
    rw [show d - 1 - h = d - (h+1) by omega]
    exact hP

theorem eval_bound (hf : hom d f) (hs : sf m f) (hw : mass f ≤ 2^m)
    {R : ℕ} (hx : ∀ i < m, (x i).natAbs ≤ R) :
    (eval f x).natAbs ≤ 2^m * R^d := by
  have h := size_coeff (x:=x) (y:=fun _ => 0) (R:=R) 1
    (by intro i hi; simpa using hx i hi) hf hs
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hw)
  simpa [Obstruction.size,coeff_base] using h

theorem eval_small (hf : hom j f) (hs : sf m f) (hw : mass f ≤ 2^m)
    (hx : ∀ i < m, 2^L * (x i).natAbs ≤ 2^b) :
    (eval f x).natAbs^8 * 2^(8*(L*j)) ≤ 2^(8*m+5*0+8*(b*j)) := by
  have hu : ∀ i < m, (mult (2^L) x i).natAbs ≤ 2^b := by
    intro i hi
    simpa [mult,Int.natAbs_mul,Int.natAbs_pow] using hx i hi
  have h := eval_bound hf hs hw hu
  rw [eval_mult hf,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at h
  have he : (eval f x).natAbs * 2^(L*j) ≤ 2^(m+b*j) := by
    rw [Nat.pow_add, Nat.pow_mul,Nat.pow_mul,Nat.mul_comm (eval f x).natAbs]
    exact h
  have hp := Nat.pow_le_pow_left he 8
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (L*j) 8,
      Nat.mul_comm (m+b*j) 8,Nat.mul_add] at hp
  exact hp

theorem eval_large (hf : hom j f) (hs : sf m f) (hw : mass f ≤ 2^m)
    (hj : j ≤ d) (hx : ∀ i < m, (x i).natAbs ≤ 2*2^b) :
    (eval f x).natAbs^8 ≤ 2^(8*(m+d)+5*0+8*(b*j)) := by
  have he : (eval f x).natAbs ≤ 2^(m+d+b*j) := by
    apply Nat.le_trans (eval_bound hf hs hw hx)
    rw [Nat.mul_pow, ← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,Nat.add_assoc]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp := Nat.pow_le_pow_left he 8
  rw [← Nat.pow_mul,Nat.mul_comm _ 8,Nat.mul_add] at hp
  exact hp

/-- An arithmetic reading, written entirely in numerators over the grid
denominator. L and q are integer lower bounds on the log accuracy and
log modulus. The only bound on the direction z is its directional degree. -/
structure Reading (m s b L q : ℕ) (w : ℤ) (T g z : Vec) : Prop where
  acc : 8 ≤ L
  modulus : 2 ≤ w
  scale : 2^q ≤ w.natAbs
  cost : 128*(b*s + max L q*s) ≤ m*max L q
  error : ∀ i < m, 2^L * (gridError b w T g z i).natAbs ≤ 2^b

theorem short_excludes {w : ℤ} {T g : Vec} (hd : 4*d = m) (hm : 512 ≤ m)
    (hf : hom d f) (hs : sf m f) (hw : mass f ≤ 2^m) (hn : eval f T = 1)
    (ht : ∀ i < m, (T i).natAbs ≤ 1)
    (hl : lowDegree f z s) (hr : Reading m s b L q w T g z) : False := by
  obtain ⟨hL,hmod,hq,hcost,herr⟩ := hr
  have hsmall : 128*s ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < max L q by omega)
    rw [Nat.mul_assoc, Nat.mul_comm s]
    omega
  by_cases ha : max L q ≤ 8*L
  · apply collection_I (B:=0) hd rfl hm hL ha hmod (by omega)
      (show 128*(b*s) ≤ m*max L q by omega) hsmall hf hs hl hn
    apply project_short hf hs hl hw
    exact fun _ hu hv hz ht' => ⟨hu,hz,eval_small hu hv ht' herr⟩
  have hmax : max L q = q := by omega
  rw [hmax] at hcost
  have herr' : ∀ i < m, 256*(gridError b w T g z i).natAbs ≤ (2^b : ℤ).natAbs := by
    intro i hi
    rw [Int.natAbs_pow]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hL)).trans (herr i hi)
  have hx : ∀ i < m, (gridApprox b w g z i).natAbs ≤ 2*2^b := by
    intro i hi
    have he : gridApprox b w g z i = 2^b*T i + -(gridError b w T g z i) := by
      simp only [gridApprox,gridError,plus,mult]
      ring
    have hy : (gridError b w T g z i).natAbs ≤ 2^b :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (herr i hi)
    rw [he]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow]
    have h := Nat.mul_le_mul_left (2^b) (ht i hi)
    change 2^b * (T i).natAbs + _ ≤ _
    omega
  apply collection_II (B:=0) hd rfl hm (show 64 < q by omega) hq (by omega) hcost
    hf hs hn (by decide) ht (by simpa using hw) herr'
  apply project_short hf hs hl hw
  exact fun _ hu hv hz ht' => ⟨hu,hz,eval_large hu hv ht' (by omega) hx⟩


/- Every row has `1 + ℓ₁` possible integer scores. Shifting each negative
entry separately makes the interval start at zero. -/
section Siegel

variable {J I : Type} [Fintype J] [Fintype I]

def width (a : J → ℤ) : ℕ := 1 + ∑ j, (a j).natAbs

def imageSize (A : I → J → ℤ) : ℕ := ∏ i, width (A i)

def digit (v : ℤ) (x : Bool) : ℕ := if x then v.toNat else (-v).toNat

def sign (x y : Bool) : ℤ := (if x then 1 else 0) - (if y then 1 else 0)

theorem digit_delta (v : ℤ) (x y : Bool) :
    (digit v x:ℤ) - digit v y = v * sign x y := by
  cases x <;> cases y <;> simp [digit,sign] <;> omega

def rowCode (a : J → ℤ) (u : J → Bool) : Fin (width a) := by
  refine ⟨∑ j, digit (a j) (u j),?_⟩
  have h : ∑ j, digit (a j) (u j) ≤ ∑ j, (a j).natAbs := by
    apply Finset.sum_le_sum
    intro j _
    unfold digit; split <;> omega
  unfold width; omega

def kernel (A : I → J → ℤ) (c : J → ℤ) : Prop := ∀ i, ∑ j, A i j * c j = 0

theorem row_difference (a : J → ℤ) (u v : J → Bool) :
    ∑ j, a j * sign (u j) (v j) =
      ((rowCode a u).val : ℤ) - (rowCode a v).val := by
  simp only [rowCode, Nat.cast_sum, ← sum_sub_distrib, digit_delta]

theorem short_kernel (A : I → J → ℤ) (ha : imageSize A < 2^Fintype.card J) :
    ∃ (c : J → ℤ) (V : J), c V = 1 ∧ (∀ j, (c j).natAbs ≤ 1) ∧ kernel A c := by
  classical
  let code (u : J → Bool) (i : I) := rowCode (A i) u
  have hc : Fintype.card ((i : I) → Fin (width (A i))) < Fintype.card (J → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool,Fintype.card_pi]
    simpa only [Fintype.card_fin] using ha
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  have hv : ∃ V, u V ≠ v V := by
    by_contra h
    exact hne (funext fun j => Classical.byContradiction fun h' => h ⟨j,h'⟩)
  obtain ⟨V,hV⟩ := hv
  have aux (p t : J → Bool) (h₁ : code p = code t) (h₂ : sign (p V) (t V) = 1) :
      ∃ (c : J → ℤ) (V : J), c V = 1 ∧ (∀ j, (c j).natAbs ≤ 1) ∧ kernel A c := by
    refine ⟨fun j => sign (p j) (t j),V,h₂,?_,?_⟩
    · intro j; dsimp only; cases p j <;> cases t j <;> decide
    · intro i
      rw [row_difference,show rowCode (A i) p = rowCode (A i) t from congrFun h₁ i,sub_self]
  have h : sign (u V) (v V) = 1 ∨ sign (v V) (u V) = 1 := by
    cases hu : u V <;> cases hv : v V <;> simp_all [sign]
  exact h.elim (aux u v he) (aux v u he.symm)

end Siegel

abbrev Column (m d : ℕ) := ↥((range m).powersetCard d)

theorem column_count (m d : ℕ) : Fintype.card (Column m d) = m.choose d := by
  simp [Column]

theorem column_bound (m d : ℕ) : Fintype.card (Column m d) ≤ 2^m := by
  have h : (range m).powersetCard d ⊆ (range m).powerset :=
    fun _ hx => mem_powerset.mpr (mem_powersetCard.mp hx).1
  simpa [Column] using card_le_card h

def indicator (V : Finset ℕ) : Vec := fun i => if i ∈ V then 1 else 0

theorem indicator_bound (V : Finset ℕ) (i : ℕ) : (indicator V i).natAbs ≤ 1 := by
  unfold indicator; split <;> decide

theorem indicator_line (V : Finset ℕ) (u : List ℕ) :
    line (indicator V) (indicator V) u 0 = if u.toFinset ⊆ V then 1 else 0 := by
  induction u with
  | nil => simp [line]
  | cons i u ih =>
    by_cases hi : i ∈ V <;> simp [line,ih,indicator,hi,insert_subset_iff]

theorem indicator_delta (V W : Column m d) :
    line (indicator V.val) (indicator V.val) W.val.toList 0 = if W = V then 1 else 0 := by
  rw [indicator_line,Finset.toList_toFinset]
  have h : W.val ⊆ V.val ↔ W = V := by
    constructor
    · intro h
      apply Subtype.ext
      exact eq_of_subset_of_card_le h (by
        rw [(mem_powersetCard.mp V.property).2,(mem_powersetCard.mp W.property).2])
    · rintro rfl; exact Subset.rfl
  simp only [h]

noncomputable def polynomial (c : Column m d → ℤ) : Form :=
  univ.toList.map fun j : Column m d => (c j,j.val.toList)

theorem polynomial_hom (c : Column m d → ℤ) : hom d (polynomial c) := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  simpa using (mem_powersetCard.mp j.property).2

theorem polynomial_sf (c : Column m d → ℤ) : sf m (polynomial c) := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨Finset.nodup_toList _, fun i hi =>
    mem_range.mp ((mem_powersetCard.mp j.property).1 (Finset.mem_toList.mp hi))⟩

theorem polynomial_mass (c : Column m d → ℤ) (hc : ∀ j, (c j).natAbs ≤ 1) :
    mass (polynomial c) ≤ 2^m := by
  apply Nat.le_trans _ (column_bound m d)
  rw [← Finset.card_univ,← Finset.length_toList]
  unfold polynomial
  generalize (univ : Finset (Column m d)).toList = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    simp only [List.map_cons,mass,List.length_cons]
    have := hc j
    omega

theorem polynomial_coeff (c : Column m d → ℤ) (x z : Vec) (k : ℕ) :
    coeff x z (polynomial c) k =
      ∑ j : Column m d, c j * line x z j.val.toList k := by
  unfold polynomial
  rw [←Finset.sum_map_toList]
  generalize (univ : Finset (Column m d)).toList = l
  induction l with
  | nil => rfl
  | cons j l ih => simp [coeff,ih]

theorem polynomial_eval (c : Column m d → ℤ) (V : Column m d) :
    eval (polynomial c) (indicator V.val) = c V := by
  unfold eval
  rw [polynomial_coeff]
  simp [indicator_delta]

/-- Every row is a linear equation on the coefficients of squarefree
monomials. `specified` states the directional identities imposed on *all*
solutions of this finite matrix. -/
def specified {I : Type} (A : I → Column m d → ℤ) (z : Vec) (s : ℕ) :=
  ∀ c, kernel A c → lowDegree (polynomial c) z s

def avoids {I : Type} (A : I → Column m d → ℤ) (V : Column m d) :=
  ∀ {s b L q : ℕ} {w : ℤ} {g z : Vec},
    specified A z s → ¬Reading m s b L q w (indicator V.val) g z

theorem selected_avoids {I : Type} {A : I → Column m d → ℤ}
    (hd : 4*d = m) (hm : 512 ≤ m) {V : Column m d} {c : Column m d → ℤ}
    (hn : c V = 1) (hs : ∀ j, (c j).natAbs ≤ 1) (hk : kernel A c) :
    avoids A V := by
  intro s b L q w g z ha hr
  exact short_excludes hd hm (polynomial_hom c) (polynomial_sf c) (polynomial_mass c hs)
    ((polynomial_eval c V).trans hn) (fun i _ => indicator_bound _ i) (ha c hk) hr

/-- A finite simultaneous matrix suffices for a single pattern at all
scales and for all error directions. Searching its ternary kernel does
not give the running time of Theorem 4.1. -/
theorem select {I : Type} [Fintype I] (A : I → Column m d → ℤ)
    (hd : 4*d = m) (hm : 512 ≤ m) (ha : imageSize A < 2^(m.choose d)) :
    ∃ V : Column m d, avoids A V := by
  rw [←column_count] at ha
  obtain ⟨c,V,hn,hs,hk⟩ := short_kernel A ha
  exact ⟨V,selected_avoids hd hm hn hs hk⟩

/-- Once an interior coefficient vanishes as a polynomial in the base
point, every higher coefficient vanishes. -/
theorem coefficient_up {k : ℕ} (hf : sf m f)
    (h : ∀ a, coeff a z f k = 0) (x : Vec) : coeff x z f (k+1) = 0 := by
  have hd := directional hf x z k
  apply (Int.mul_eq_zero.mp (hd.symm.trans ?_)).resolve_left (by omega)
  apply series_zero
  intro i _
  have he := coeff_bump hf x z i k
  rw [h,h,zero_add] at he
  exact Int.mul_eq_zero.mpr (Or.inr he.symm)

theorem coefficient_low {k : ℕ} (hf : sf m f)
    (h : ∀ a, coeff a z f k = 0) :
    ∀ j, k ≤ j → ∀ x, coeff x z f j = 0 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact coefficient_up hf ih

def scale (v : ℤ) (f : Form) : Form := f.map fun t => (v*t.1,t.2)

theorem coeff_scale_form (v : ℤ) (x z : Vec) (k : ℕ) (f : Form) :
    coeff x z (scale v f) k = v*coeff x z f k := by
  induction f with
  | nil => simp [scale,coeff]
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    change coeff _ _ ((v*c,u)::scale v f) _ = _
    rw [coeff,coeff,ih,mul_add,mul_assoc]

theorem coeff_append (x z : Vec) (k : ℕ) (p f : Form) :
    coeff x z (p++f) k = coeff x z p k + coeff x z f k := by
  induction p with
  | nil => simp [coeff]
  | cons t p ih =>
    rcases t with ⟨c,u⟩
    rw [List.cons_append,coeff,coeff,ih,add_assoc]

def D (f : Form) (v : Vec) : ℕ → Form
 | 0 => []
 | n+1 => D f v n ++ scale (v n) (deriv n f)

theorem D_coeff (f : Form) (v x z : Vec) (m k : ℕ) :
    coeff x z (D f v m) k = series m (fun i => v i * coeff x z (deriv i f) k) := by
  induction m with
  | zero => rfl
  | succ n ih => rw [D,series,coeff_append,coeff_scale_form,ih]

theorem D_sf (v : Vec) (h : sf m f) (j : ℕ) : sf m (D f v j) := by
  have hd (i : ℕ) : sf m (deriv i f) := by
    induction f with
    | nil => simp [deriv,sf]
    | cons t f ih =>
      rcases t with ⟨c,u⟩
      have ht : sf m f := fun t ht => h t (List.mem_cons_of_mem _ ht)
      obtain ⟨hu,hv⟩ := h (c,u) List.mem_cons_self
      rw [deriv]
      split
      · intro t h'
        rcases List.mem_cons.mp h' with rfl | hy
        · exact ⟨hu.erase i, fun j hj => hv j (List.erase_subset hj)⟩
        · exact ih ht _ hy
      · exact ih ht
  induction j with
  | zero => simp [D,sf]
  | succ n ih =>
    intro t ht
    rw [D] at ht
    rcases List.mem_append.mp ht with ht|ht
    · exact ih _ ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact hd n p hp

theorem D_low (v : Vec) (h : sf m f) (hl : lowDegree f z s) :
    lowDegree (D f v m) z s := by
  intro x k hk
  rw [D_coeff]
  apply series_zero
  intro i _
  rw [low_deriv h hl i x k hk,mul_zero]

theorem D_self (h : sf m f) (hl : lowDegree f z s) {k : ℕ} (hk : s ≤ k) (x : Vec) :
    coeff x z (D f z m) k = 0 := by
  rw [D_coeff, directional h, hl x (k+1) (by omega), mul_zero]

theorem lowDegree_add {s t : ℕ} {u v : Vec} (h : sf m f)
    (hu : lowDegree f u s) (hv : lowDegree f v t) :
    lowDegree f (plus u v) (s+t) := by
  suffices aux : ∀ n, ∀ (p : Form) (a b : ℕ), sf m p → lowDegree p u a → lowDegree p v b →
      a+b < n → ∀ x, coeff x (plus u v) p n = 0 from
    fun x k hk => aux k f s t h hu hv hk x
  intro n
  induction n with
  | zero => intro p a b _ _ _ h'; omega
  | succ n ih =>
    intro p a b hp ha hb hn x
    have h₁ : coeff x (plus u v) (D p u m) n = 0 := by
      by_cases ha' : a = 0
      · apply coefficient_low (z:=plus u v) (k:=0) (D_sf u hp m) _ n (by omega)
        intro y
        rw [coeff_base, ←coeff_base y u]
        exact D_self hp ha (by omega) y
      · exact ih _ (a-1) b (D_sf u hp m) (fun y k hk => D_self hp ha (by omega) y)
          (D_low u hp hb) (by omega) x
    have h₂ : coeff x (plus u v) (D p v m) n = 0 := by
      by_cases hb' : b = 0
      · apply coefficient_low (z:=plus u v) (k:=0) (D_sf v hp m) _ n (by omega)
        intro y
        rw [coeff_base, ←coeff_base y v]
        exact D_self hp hb (by omega) y
      · exact ih _ a (b-1) (D_sf v hp m) (D_low v hp ha)
          (fun y k hk => D_self hp hb (by omega) y) (by omega) x
    have hd := directional hp x (plus u v) n
    apply (Int.mul_eq_zero.mp (hd.symm.trans ?_)).resolve_left (by omega)
    rw [D_coeff] at h₁ h₂
    have he := series_add m (fun i => u i * coeff x (plus u v) (deriv i p) n)
      (fun i => v i * coeff x (plus u v) (deriv i p) n)
    rw [h₁,h₂,add_zero] at he
    simp only [←add_mul] at he
    exact he

theorem line_reverse (x z : Vec) (u : List ℕ) (k : ℕ) (hk : k ≤ u.length) :
    line x z u k = line z x u (u.length-k) := by
  induction u generalizing k with
  | nil => simp [line,show k=0 by simpa using hk]
  | cons i u ih =>
    rw [List.length_cons] at hk ⊢
    cases k with
    | zero =>
      rw [Nat.sub_zero,line,line,line_large _ _ u (u.length+1) (by omega),
          ih 0 (by omega),Nat.sub_zero,mul_zero,zero_add]
    | succ k =>
      rw [Nat.succ_sub_succ_eq_sub,line]
      by_cases he : k = u.length
      · subst k
        rw [Nat.sub_self,line_large _ _ _ _ (by omega), ih _ (by omega), Nat.sub_self,
            mul_zero,zero_add,line]
      · rw [show u.length - k = (u.length-(k+1))+1 by omega,line,
            ih (k+1) (by omega),ih k (by omega)]
        rw [show u.length - k = (u.length-(k+1))+1 by omega,add_comm]

theorem coeff_reverse (hf : hom d f) (x z : Vec) (k : ℕ) (hk : k ≤ d) :
    coeff x z f k = coeff z x f (d-k) := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have hu : u.length = d := hf _ List.mem_cons_self
    have ht : hom d f := fun t h => hf t (List.mem_cons_of_mem _ h)
    rw [coeff,coeff,line_reverse _ _ _ _ (by omega),hu,ih ht]

def weight (z : Vec) (I U : Finset ℕ) : ℤ :=
  if I ⊆ U then ∏ i ∈ U \ I, z i else 0

def partialAt (z : Vec) (I : Finset ℕ) : Form → ℤ
 | [] => 0
 | (c,u)::f => c * weight z I u.toFinset + partialAt z I f

theorem line_zero_prod (z : Vec) (u : List ℕ) (hu : u.Nodup) :
    line z z u 0 = ∏ i ∈ u.toFinset, z i := by
  induction u with
  | nil => simp [line]
  | cons i u ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hu
    rw [line,ih ht,List.toFinset_cons,Finset.prod_insert (by simpa using hi)]

theorem partial_empty (z : Vec) (hs : sf m f) :
    partialAt z ∅ f = eval f z := by
  unfold eval
  induction f with
  | nil => rfl
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have hu : u.Nodup := (hs _ List.mem_cons_self).1
    have ht : sf m f := fun t h => hs t (List.mem_cons_of_mem _ h)
    rw [partialAt,coeff,ih ht,line_zero_prod _ _ hu]
    simp [weight]

theorem weight_erase (z : Vec) (i : ℕ) (I U : Finset ℕ) (hu : i ∈ U) :
    weight z I (U.erase i) =
      if i ∈ I then 0 else weight z (insert i I) U := by
  have h₁ : I ⊆ U.erase i ↔ i ∉ I ∧ I ⊆ U := by
    constructor
    · exact fun h => ⟨fun hn => (Finset.mem_erase.mp (h hn)).1 rfl,
        fun _ he => (Finset.mem_erase.mp (h he)).2⟩
    · rintro ⟨hn,hs⟩ j hj
      exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj),hs hj⟩
  have h₂ : U.erase i \ I = U \ insert i I := by
    ext j; simp; tauto
  by_cases hi : i ∈ I <;> simp [weight,h₁,h₂,insert_subset_iff,hi,hu]

theorem partial_deriv (hs : sf m f) (z : Vec) (i : ℕ) (I : Finset ℕ) :
    partialAt z I (deriv i f) =
      if i ∈ I then 0 else partialAt z (insert i I) f := by
  induction f with
  | nil => simp [partialAt,deriv]
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have hu : u.Nodup := (hs _ List.mem_cons_self).1
    have ht : sf m f := fun t h => hs t (List.mem_cons_of_mem _ h)
    rw [deriv,partialAt]
    by_cases hi : i ∈ u
    · have he : (u.erase i).toFinset = u.toFinset.erase i := by
        ext j
        simp [hu.mem_erase_iff]
      rw [if_pos hi,partialAt,he,weight_erase _ _ _ _ (by simpa using hi),ih ht]
      split <;> simp
    · rw [if_neg hi,ih ht]
      have hw : weight z (insert i I) u.toFinset = 0 := by
        simp [weight,insert_subset_iff,hi]
      rw [hw,mul_zero,zero_add]

theorem vanish_from_rows {k : ℕ} (hh : hom d f) (hs : sf m f)
    (h : ∀ I : Column m k, partialAt z I.val f = 0) : vanish m z k f := by
  induction k generalizing f d with
  | zero =>
    exact (partial_empty z hs).symm.trans (h ⟨∅,by simp⟩)
  | succ k ih =>
    intro i hi
    obtain ⟨hd,hs'⟩ := deriv_valid hh hs i
    apply ih hd hs'
    intro I
    rw [partial_deriv hs]
    split
    · rfl
    next hni =>
      have ht := mem_powersetCard.mp I.property
      have hI : insert i I.val ∈ (range m).powersetCard (k+1) := by
        rw [mem_powersetCard,insert_subset_iff,card_insert_of_notMem hni,ht.2]
        exact ⟨⟨mem_range.mpr hi,ht.1⟩,rfl⟩
      exact h ⟨_,hI⟩

theorem degree_from_rows {k : ℕ} (hk : k ≤ d) (hp : 0 < k)
    (hh : hom d f) (hs : sf m f)
    (h : ∀ I : Column m (d-k), partialAt z I.val f = 0) : lowDegree f z (k-1) := by
  have hv := vanish_from_rows hh hs h
  have hu : ∀ x, coeff x z f k = 0 := by
    intro x
    rw [coeff_reverse hh _ _ _ hk]
    exact coeff_zero hh hs hv x
  exact fun x l hl => coefficient_low hs hu l (by omega) x

theorem polynomial_partial (c : Column m d → ℤ) (z : Vec) (I : Finset ℕ) :
    partialAt z I (polynomial c) = ∑ j : Column m d, weight z I j.val * c j := by
  unfold polynomial
  rw [←Finset.sum_map_toList]
  generalize (univ : Finset (Column m d)).toList = l
  induction l with
  | nil => rfl
  | cons j l ih => simp [partialAt,ih,mul_comm]


/- An explicit simultaneous matrix for product families. Each row records
the residual variables and the three histograms of the removed positions.
All of its entries are 0 or 1. -/
section Cubic

variable {N k r : ℕ}

abbrev Hist (N k : ℕ) :=
  ↥((univ : Finset (Fin N → Fin (k+1))).filter fun u => ∑ j, (u j).val = k)

def hist (a : ℕ → Fin N) (U : Finset ℕ) (h : U.card = k) : Hist N k := by
  let v (j : Fin N) : Fin (k+1) :=
    ⟨(U.filter fun i => a i = j).card, Nat.lt_succ_of_le ((card_filter_le _ _).trans h.le)⟩
  refine ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change ∑ j : Fin N, (U.filter fun i => a i = j).card = k
  rw [sum_card_fiberwise_eq_card_filter]
  simpa using h

theorem grouped_product (a : ℕ → Fin N) (v : Fin N → ℤ) (U : Finset ℕ) (h : U.card = k) :
    ∏ i ∈ U, v (a i) = ∏ j, v j ^ ((hist a U h).val j).val := by
  rw [←prod_fiberwise U a (fun i => v (a i))]
  apply prod_congr rfl
  intro j _
  change _ = v j ^ (U.filter fun i => a i = j).card
  rw [←prod_const]
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

abbrev Addresses (N : ℕ) := Fin 3 → ℕ → Fin N
abbrev Factors (N : ℕ) := Fin 3 → Fin N → ℤ
abbrev Profile (N k : ℕ) := Fin 3 → Hist N k

def atom (a : Addresses N) (p : Factors N) : Vec := fun i => ∏ l, p l (a l i)

def atomValue (p : Factors N) (u : Profile N k) : ℤ :=
  ∏ l, ∏ j, p l j ^ ((u l).val j).val

theorem residual_size (hk : k ≤ d) {I : Column m (d-k)} {V : Column m d}
    (hi : I.val ⊆ V.val) : (V.val \ I.val).card = k := by
  rw [card_sdiff_of_subset hi,(mem_powersetCard.mp V.property).2,
    (mem_powersetCard.mp I.property).2]
  omega

def profile (a : Addresses N) (hk : k ≤ d) (I : Column m (d-k)) (V : Column m d)
    (hi : I.val ⊆ V.val) : Profile N k :=
  fun l => hist (a l) (V.val \ I.val) (residual_size hk hi)

abbrev Row (m d N k : ℕ) := Column m (d-k) × Profile N k

def matrix (a : Addresses N) (hk : k ≤ d) (r : Row m d N k) (V : Column m d) : ℤ :=
  if h : r.1.val ⊆ V.val then
    if profile a hk r.1 V h = r.2 then 1 else 0
  else 0

theorem matrix_small (a : Addresses N) (hk : k ≤ d) (r : Row m d N k)
    (V : Column m d) : (matrix a hk r V).natAbs ≤ 1 := by
  unfold matrix; split <;> [split; skip] <;> decide

theorem matrix_identity (a : Addresses N) (p : Factors N) (hk : k ≤ d)
    (I : Column m (d-k)) (V : Column m d) :
    weight (atom a p) I.val V.val =
      ∑ u : Profile N k, atomValue p u * matrix a hk (I,u) V := by
  by_cases hi : I.val ⊆ V.val
  · have he : (∏ i ∈ V.val \ I.val, atom a p i) = atomValue p (profile a hk I V hi) := by
      unfold atom atomValue
      rw [prod_comm]
      apply prod_congr rfl
      intro l _
      exact grouped_product (a l) (p l) _ (residual_size hk hi)
    rw [sum_eq_single (profile a hk I V hi)]
    · simpa [weight,hi,matrix] using he
    · intro u _ hne
      simp [matrix,hi,Ne.symm hne]
    · simp
  · simp [weight,hi,matrix]

theorem matrix_specified (a : Addresses N) (p : Factors N) (hk : k ≤ d) (hp : 0 < k) :
    specified (m:=m) (matrix a hk) (atom a p) (k-1) := by
  intro c hc
  apply degree_from_rows hk hp (polynomial_hom c) (polynomial_sf c)
  intro I
  rw [polynomial_partial]
  simp only [matrix_identity a p hk I,Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro u _
  simp only [mul_assoc, ← Finset.mul_sum, hc (I,u),mul_zero]

def atoms (a : Addresses N) (p : Fin r → Factors N) : Vec :=
  fun i => ∑ j, atom a (p j) i

theorem atoms_specified (a : Addresses N) (p : Fin r → Factors N) (hk : k ≤ d)
    (hp : 0 < k) : specified (m:=m) (matrix a hk) (atoms a p) (r*(k-1)) := by
  intro c hc
  have aux (U : Finset (Fin r)) :
      lowDegree (polynomial c) (fun i => ∑ j ∈ U, atom a (p j) i) (U.card*(k-1)) := by
    induction U using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,card_empty,zero_mul]
      intro x j hj
      have h := coeff_scale x (fun _ => 0) (polynomial_hom c) j 1 0
      rw [show mult 1 x = x from funext (by intro; simp [mult]),
          show mult 0 (fun _ => 0) = (fun _ => 0) from funext (by intro; simp [mult]),
          zero_pow hj.ne',mul_zero,zero_mul] at h
      exact h
    | @insert j U hj ih =>
      rw [card_insert_of_notMem hj,add_mul,one_mul,add_comm (U.card * _)]
      simp only [Finset.sum_insert hj]
      exact lowDegree_add (polynomial_sf c) (matrix_specified a (p j) hk hp c hc) ih
  simpa [atoms] using aux univ

theorem line_agree {v : Vec} (hz : ∀ i < m, z i = v i)
    (x : Vec) (u : List ℕ) (hu : ∀ i ∈ u, i < m) (k : ℕ) :
    line x z u k = line x v u k := by
  induction u generalizing k with
  | nil => rfl
  | cons i u ih =>
    have hi := hz i (hu i List.mem_cons_self)
    have ht : ∀ j ∈ u, j < m := fun _ h => hu _ (List.mem_cons_of_mem _ h)
    cases k <;> simp only [line,hi,ih ht]

theorem coeff_agree {v : Vec} (hz : ∀ i < m, z i = v i)
    (hf : sf m f) (x : Vec) (k : ℕ) : coeff x z f k = coeff x v f k := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have ht : sf m f := fun t h => hf _ (List.mem_cons_of_mem _ h)
    rw [coeff,coeff,line_agree hz _ _ (hf _ List.mem_cons_self).2,ih ht]

theorem atoms_cleared (a : Addresses N) (p : Fin r → Factors N) (hk : k ≤ d)
    (hp : 0 < k) {c : ℤ} (hc : c ≠ 0) (he : ∀ i < m, mult c z i = atoms a p i) :
    specified (m:=m) (matrix a hk) z (r*(k-1)) := by
  intro u hu x l hl
  have h := coeff_scale x z (polynomial_hom u) l 1 c
  rw [show mult 1 x = x from funext (by intro; simp [mult]),
    coeff_agree he (polynomial_sf u),atoms_specified a p hk hp u hu x l hl,one_pow,one_mul] at h
  exact (Int.mul_eq_zero.mp h.symm).resolve_left (Int.pow_ne_zero hc)

/- Counting the signatures by a geometric generating function. The choice
7/8 makes 2·8³ ≤ 3·7³, so the three histograms fit into the factor 3^k
gained by moving k levels down the binomial coefficients. -/

def score (k : ℕ) (i : Fin (k+1)) : ℕ := 7^i.val * 8^(k-i.val)

theorem score_bound (k : ℕ) : ∑ i : Fin (k+1), score k i ≤ 8^(k+1) := by
  unfold score
  rw [Fin.sum_univ_eq_sum_range (fun i => 7^i * 8^(k-i))]
  have h := geom_sum₂_mul_add (1:ℕ) 7 (k+1)
  rw [← geom_sum₂_comm, Nat.succ_sub_one, Nat.mul_one] at h
  exact Nat.le.intro h

theorem score_identity (u : Fin N → Fin (k+1)) (hu : ∑ j, (u j).val = k) :
    (∏ j, score k (u j)) * 8^k = 7^k * (8^k)^N := by
  unfold score
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,hu,mul_assoc]
  congr 1
  have e : 8^k = ∏ j, (8:ℕ)^(u j).val := by rw [prod_pow_eq_pow_sum,hu]
  calc
    _ = (∏ j, (8:ℕ)^(k-(u j).val)) * ∏ j, (8:ℕ)^(u j).val := by rw [←e]
    _ = ∏ _j : Fin N, (8:ℕ)^k := by
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (u i).isLt)]
    _ = _ := by simp

theorem hist_bound (N k : ℕ) :
    Fintype.card (Hist N k) * 7^k ≤ 8^(k+N) := by
  let P := (univ : Finset (Fin N → Fin (k+1))).filter fun u => ∑ j, (u j).val = k
  have he : Fintype.card (Hist N k) = P.card := Fintype.card_coe _
  rw [he]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((8:ℕ)^k)^N by exact Nat.pow_pos (Nat.pow_pos (by decide)))
  calc
    _ = ∑ _u ∈ P, 7^k * (8^k)^N := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_assoc]
    _ = ∑ u ∈ P, (∏ j, score k (u j)) * 8^k := by
      apply sum_congr rfl
      intro u hu
      exact (score_identity u (mem_filter.mp hu).2).symm
    _ ≤ ∑ u : Fin N → Fin (k+1), (∏ j, score k (u j)) * 8^k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = (∑ t : Fin (k+1), score k t)^N * 8^k := by
      rw [←sum_mul,←Fintype.prod_sum (κ:=fun _ : Fin N => Fin (k+1)) (fun _ i => score k i)]
      simp
    _ ≤ (8^(k+1))^N * 8^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (score_bound k) N)
    _ = _ := by
      rw [←pow_mul,←pow_add,←pow_mul,←pow_add]
      congr 1; ring

theorem profile_bound (N k : ℕ) :
    2^k * Fintype.card (Profile N k) ≤ 3^k * 2^(9*N) := by
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((7:ℕ)^k)^3 from Nat.pow_pos (Nat.pow_pos (by decide)))
  calc
    _ = 2^k * (Fintype.card (Hist N k)*7^k)^3 := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ 2^k * (8^(k+N))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hist_bound N k) 3)
    _ = (2*8^3)^k * 2^(9*N) := by
      rw [pow_add,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]
      rw [Nat.mul_comm k 3,Nat.mul_assoc]
      congr 2
      change ((2^3:ℕ)^(N*3)) = _
      rw [←pow_mul]; congr 1; ring
    _ ≤ (3*7^3)^k * 2^(9*N) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 3 k]; ring

theorem choose_bound (hd : 4*d = m) (hk : k ≤ d) :
    3^k * m.choose (d-k) ≤ m.choose d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.choose_succ_right_eq m (d-(k+1))
    rw [show d-(k+1)+1=d-k by omega] at h
    have e : 3 * m.choose (d-(k+1)) ≤ m.choose (d-k) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < d-k by omega)
      rw [h, Nat.mul_comm 3, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ e).trans (ih (by omega))

theorem row_count (hd : 4*d = m) (hk : k ≤ d) (hc : (m+1)*2^(9*N) < 2^k) :
    (m+1)*Fintype.card (Row m d N k) < m.choose d := by
  have hp : 0 < m.choose d := Nat.choose_pos (by omega)
  rw [Fintype.card_prod,column_count]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
  calc
    _ = (m+1)*m.choose (d-k)*(2^k*Fintype.card (Profile N k)) := by ring
    _ ≤ (m+1)*m.choose (d-k)*(3^k*2^(9*N)) := Nat.mul_le_mul_left _ (profile_bound N k)
    _ = (m+1)*2^(9*N)*(3^k*m.choose (d-k)) := by ring
    _ ≤ (m+1)*2^(9*N)*m.choose d := Nat.mul_le_mul_left _ (choose_bound hd hk)
    _ < 2^k*m.choose d := Nat.mul_lt_mul_of_pos_right hc hp


theorem matrix_volume (a : Addresses N) (hd : 4*d = m) (hk : k ≤ d)
    (hc : (m+1)*2^(9*N) < 2^k) :
    imageSize (matrix (m:=m) a hk) < 2^(m.choose d) := by
  have hw (i : Row m d N k) : width (matrix a hk i) ≤ 2^(m+1) := by
    have h : ∑ j : Column m d, (matrix a hk i j).natAbs ≤ ∑ _ : Column m d, 1 :=
      sum_le_sum (fun j _ => matrix_small a hk i j)
    rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at h
    have : 0 < 2^m := Nat.pow_pos (by decide)
    have := column_bound m d
    unfold width; rw [pow_succ]; omega
  calc
    _ ≤ ∏ _ : Row m d N k, 2^(m+1) := prod_le_prod' (fun i _ => hw i)
    _ = 2^((m+1)*Fintype.card (Row m d N k)) := by rw [prod_const,card_univ,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) (row_count hd hk hc)

/-- Any shared value of the three address maps is allowed, so the
positions need not be the full cube or be in lexicographic order. -/
theorem cubic_pattern (a : Addresses N) (hd : 4*d = m) (hm : 512 ≤ m)
    (hk : k ≤ d) (hc : (m+1)*2^(9*N) < 2^k) :
    ∃ V : Column m d, avoids (matrix a hk) V :=
  select (matrix a hk) hd hm (matrix_volume a hd hk hc)

theorem cube_size (hn : 8 ≤ N) : 512 ≤ N^3 ∧ 16*N ≤ N^3/4 ∧
    (N^3+1)*2^(9*N) < 2^(16*N) := by
  have h₁ : 512 ≤ N^3 := Nat.pow_le_pow_left hn 3
  have h₂ : 64*N ≤ N^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right N (Nat.pow_le_pow_left hn 2)
  refine ⟨h₁,by omega,?_⟩
  have h₃ : N^3+1 ≤ (2^N)^3 := Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by decide)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₃)
  rw [←pow_mul,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem sharpen (hn : 8 ≤ N) (h : N^3 * s <
    128 * (b*(r*(16*N-1)) + s*(r*(16*N-1)))) :
    N^2 * s < 2048 * r * (b+s) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=N)
  calc
    _ = N^3*s := by ring
    _ < _ := h
    _ ≤ 128 * (b*(r*(16*N)) + s*(r*(16*N))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
    _ = _ := by ring

structure ProductReading (a : Addresses N) (T : Vec) (L q b r : ℕ) (w : ℤ) : Prop where
  acc : 8 ≤ L
  modulus : 2 ≤ w
  scale : 2^q ≤ w.natAbs
  output : ∃ (g z : Vec) (c : ℤ) (p : Fin r → Factors N), c ≠ 0 ∧
    (∀ i < N^3, mult c z i = atoms a p i) ∧
    ∀ i < N^3, 2^L * (gridError b w T g z i).natAbs ≤ 2^b

theorem quadratic_lower (a : Addresses N) (hn : 8 ≤ N)
    (V : Column (N^3) (N^3/4))
    (hV : avoids (matrix a (cube_size hn).2.1) V) {w : ℤ}
    (hr : ProductReading a (indicator V.val) L q b r w) :
    N^2 * max L q < 2048 * r * (b+max L q) := by
  obtain ⟨hL,hw,hq,g,z,c,p,hc,he,herr⟩ := hr
  apply sharpen hn
  by_contra h
  apply hV (atoms_cleared a p (cube_size hn).2.1 (by omega) hc he)
    (b:=b) (L:=L) (q:=q) (w:=w) (g:=g)
  exact ⟨hL,hw,hq,Nat.le_of_not_lt h,herr⟩

/- A deterministic search for the selected indicator. The implementation
enumerates pairs of binary column assignments, followed by a high-to-low
lexicographic selection among the resulting candidate supports. -/

def candidates {I : Type} [Fintype I]
    (A : I → Column m d → ℤ) : Finset (Column m d) :=
  univ.filter fun V => ∃ u v : Column m d → Bool,
    sign (u V) (v V) = 1 ∧ ∀ i, rowCode (A i) u = rowCode (A i) v

theorem candidates_nonempty {I : Type} [Fintype I]
    (A : I → Column m d → ℤ) (ha : imageSize A < 2^(m.choose d)) :
    (candidates A).Nonempty := by
  rw [←column_count] at ha
  obtain ⟨c,V,hn,hs,hk⟩ := short_kernel A ha
  let u : Column m d → Bool := fun j => decide (c j = 1)
  let v : Column m d → Bool := fun j => decide (c j = -1)
  have heu (j : Column m d) : sign (u j) (v j) = c j := by
    have := hs j
    simp only [u,v,sign,decide_eq_true_eq]; split <;> split <;> omega
  refine ⟨V,mem_filter.mpr ⟨mem_univ _,u,v,(heu V).trans hn,?_⟩⟩
  intro i
  apply Fin.ext
  have h := row_difference (A i) u v
  simp only [heu,hk i] at h
  omega

theorem candidates_avoid {I : Type} [Fintype I]
    (A : I → Column m d → ℤ) (hd : 4*d = m) (hm : 512 ≤ m) {V : Column m d}
    (hv : V ∈ candidates A) : avoids A V := by
  obtain ⟨u,v,h₁,h₂⟩ := (mem_filter.mp hv).2
  apply selected_avoids (c:=fun j => sign (u j) (v j)) hd hm h₁
  · intro j; cases u j <;> cases v j <;> decide
  · intro i
    rw [row_difference,h₂ i,sub_self]

def first : ℕ → Finset (Column m d) → Finset ℕ
  | 0,_ => ∅
  | n+1,S => let U := S.filter fun V => n ∉ V.val
             if U.Nonempty then first n U else insert n (first n S)

theorem first_valid (S : Finset (Column m d)) (hs : S.Nonempty) (n : ℕ) :
    ∃ V ∈ S, first n S = V.val ∩ range n := by
  induction n generalizing S with
  | zero =>
    obtain ⟨V,hv⟩ := hs
    exact ⟨V,hv,by simp [first]⟩
  | succ n ih =>
    rw [first]
    split
    next hu =>
      obtain ⟨V,hv,he⟩ := ih _ hu
      obtain ⟨hV,hno⟩ := mem_filter.mp hv
      refine ⟨V,hV,?_⟩
      rw [he]
      ext i
      by_cases hi : i = n
      · simp [hi,hno]
      · simp [show i < n+1 ↔ i < n by omega]
    next hu =>
      obtain ⟨V,hv,he⟩ := ih S hs
      have hn : n ∈ V.val := by
        by_contra h
        exact hu ⟨V,mem_filter.mpr ⟨hv,h⟩⟩
      refine ⟨V,hv,?_⟩
      rw [he]; ext i
      by_cases hi : i = n
      · simp [hi,hn]
      · simp [hi,show i < n+1 ↔ i < n by omega]

def chosen {I : Type} [Fintype I] (A : I → Column m d → ℤ) : Finset ℕ :=
  first m (candidates A)

theorem chosen_avoids {I : Type} [Fintype I]
    (A : I → Column m d → ℤ) (hd : 4*d = m) (hm : 512 ≤ m)
    (ha : imageSize A < 2^(m.choose d)) :
    ∃ V : Column m d, chosen A = V.val ∧ avoids A V := by
  obtain ⟨V,hv,he⟩ := first_valid _ (candidates_nonempty A ha) m
  have h : V.val ⊆ range m := (mem_powersetCard.mp V.property).1
  exact ⟨V,he.trans (Finset.inter_eq_left.mpr h),candidates_avoid A hd hm hv⟩


def table (a : Addresses N) (hn : 8 ≤ N) : Finset ℕ :=
  chosen (matrix (m:=N^3) a (cube_size hn).2.1)

theorem table_avoids (a : Addresses N) (hn : 8 ≤ N) (h4 : 4*(N^3/4) = N^3) :
    ∃ V : Column (N^3) (N^3/4), table a hn = V.val ∧
      avoids (matrix a (cube_size hn).2.1) V := by
  obtain ⟨hm,hk,hc⟩ := cube_size hn
  exact chosen_avoids _ h4 hm (matrix_volume a h4 hk hc)

theorem table_lower (a : Addresses N) (hn : 8 ≤ N) (h4 : 4*(N^3/4) = N^3)
    {w : ℤ} (hr : ProductReading a (indicator (table a hn)) L q b r w) :
    N^2 * max L q < 2048*r*(b + max L q) := by
  obtain ⟨V,hV,ha⟩ := table_avoids a hn h4
  rw [hV] at hr
  exact quadratic_lower a hn V ha hr


abbrev Tables (N r : ℕ) := Fin r → Fin 3 → Fin N → ℚ

def output (a : Addresses N) (p : Tables N r) (i : ℕ) : ℚ :=
  ∑ j, ∏ l, p j l (a l i)

theorem clear_table {ι : Type} [Fintype ι] (v : ι → ℚ) :
    ∃ (c : ℤ) (u : ι → ℤ), c ≠ 0 ∧ ∀ i, (u i : ℚ) = c*v i := by
  classical
  let D (i : ι) : ℤ := (v i).den
  have hd (i : ι) : D i ≠ 0 := by unfold D; exact_mod_cast (v i).den_nz
  refine ⟨∏ i, D i,fun i => (∏ j ∈ univ.erase i, D j) * (v i).num,
    prod_ne_zero_iff.mpr (fun i _ => hd i),?_⟩
  intro i
  have he : ((v i).num : ℚ) = (D i:ℚ) * v i := by
    have hneq : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_nz
    have h := (div_eq_iff hneq).mp (Rat.num_div_den (v i))
    rw [h,mul_comm]; simp [D]
  rw [←prod_erase_mul univ D (mem_univ i),Int.cast_mul,Int.cast_mul,he,mul_assoc]

theorem clear_output (a : Addresses N) (p : Tables N r)
    (hz : ∀ i < m, (z i:ℚ) = 2^b * output a p i) :
    ∃ (c : ℤ) (u : Fin r → Factors N), c ≠ 0 ∧
      ∀ i < m, mult c z i = atoms a u i := by
  let scaleFactor (l : Fin 3) : ℚ := if l = 0 then 2^b else 1
  let v (x : Fin r × Fin 3 × Fin N) :=
    scaleFactor x.2.1 * p x.1 x.2.1 x.2.2
  obtain ⟨c,u,hc,hu⟩ := clear_table v
  refine ⟨c^3,fun j l t => u (j,l,t),pow_ne_zero _ hc,?_⟩
  intro i hi
  apply Int.cast_injective (α:=ℚ)
  have hscale : ∏ l, scaleFactor l = (2:ℚ)^b := by simp [scaleFactor]
  simp only [mult,Int.cast_mul,Int.cast_pow,hz i hi,output,atoms,atom,
    Int.cast_sum,Int.cast_prod,hu,v,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,hscale,Finset.mul_sum]

/-- Rational cubic products, without factor-size bounds. -/
def RationalReading (a : Addresses N) (T : Vec) (K : ℚ) (w : ℤ) (b r : ℕ) :=
  ∃ (g z : Vec) (p : Tables N r), ∀ i < N^3,
    (z i:ℚ) = 2^b * output a p i ∧
    |(T i:ℚ) - output a p i - w * g i| ≤ 1/K

theorem rational_to_grid {a : Addresses N} {T : Vec} {K : ℚ} {w : ℤ}
    (hL : 8 ≤ L) (hk : (2:ℚ)^L ≤ K) (hw : 2 ≤ w) (hq : 2^q ≤ w.natAbs)
    (hr : RationalReading a T K w b r) : ProductReading a T L q b r w := by
  obtain ⟨g,z,p,hp⟩ := hr
  obtain ⟨c,u,hc,hu⟩ := clear_output a p (z:=z) (m:=N^3) (b:=b)
    (fun i hi => (hp i hi).1)
  refine ⟨hL,hw,hq,g,z,c,u,hc,hu,?_⟩
  intro i hi
  obtain ⟨hz,he⟩ := hp i hi
  have hK : (0:ℚ) < K := lt_of_lt_of_le (by positivity) hk
  have hδ := (le_div_iff₀ hK).mp he
  have hε := le_trans (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) hδ
  have hnum : (gridError b w T g z i : ℚ) =
      2^b * ((T i:ℚ) - output a p i - w * g i) := by
    simp only [gridError,plus,mult]
    push_cast
    rw [hz]
    ring
  have hb : 2^L * |(gridError b w T g z i:ℚ)| ≤ (2:ℚ)^b := by
    rw [hnum, abs_mul, abs_of_pos (by positivity : 0 < (2:ℚ)^b)]
    calc
      _ = (2:ℚ)^b * (|(T i:ℚ) - output a p i - w*g i| * 2^L) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hε (show (0:ℚ) ≤ 2^b by positivity)
  have hx : (↑(gridError b w T g z i).natAbs : ℚ) = |(gridError b w T g z i:ℚ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [← hx] at hb
  exact_mod_cast hb

theorem rational_quadratic_lower (a : Addresses N) (hn : 8 ≤ N)
    (h4 : 4*(N^3/4) = N^3) {K : ℚ} {w : ℤ}
    (hL : 8 ≤ L) (hk : (2:ℚ)^L ≤ K) (hw : 2 ≤ w) (hq : 2^q ≤ w.natAbs)
    (hr : RationalReading a (indicator (table a hn)) K w b r) :
    N^2 * max L q < 2048*r*(b+max L q) :=
  table_lower a hn h4 (rational_to_grid hL hk hw hq hr)

/- Uniformity over all bit orders. The only overhead of allowing another
address map is one more copy of the row set. -/
section Simultaneous
variable {ι : Type} [Fintype ι]

def combined (a : ι → Addresses N) (hk : k ≤ d)
    (i : ι × Row m d N k) (V : Column m d) : ℤ := matrix (a i.1) hk i.2 V

theorem combined_volume (a : ι → Addresses N) (hd : 4*d = m) (hk : k ≤ d)
    (hc : Fintype.card ι*(m+1)*2^(9*N) < 2^k) :
    imageSize (combined (m:=m) a hk) < 2^(m.choose d) := by
  have hw (i : ι × Row m d N k) : width (combined a hk i) ≤ 2^(m+1) := by
    have h : ∑ j : Column m d, (combined a hk i j).natAbs ≤ ∑ _ : Column m d, 1 :=
      sum_le_sum (fun j _ => matrix_small (a i.1) hk i.2 j)
    rw [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at h
    have : 0 < 2^m := Nat.pow_pos (by decide)
    have := column_bound m d
    unfold width; rw [pow_succ]; omega
  have hrow : (m+1)*Fintype.card (ι × Row m d N k) < m.choose d := by
    have hp : 0 < m.choose d := Nat.choose_pos (by omega)
    rw [Fintype.card_prod,Fintype.card_prod,column_count]
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    calc
      _ = Fintype.card ι*(m+1)*m.choose (d-k)*(2^k*Fintype.card (Profile N k)) := by ring
      _ ≤ Fintype.card ι*(m+1)*m.choose (d-k)*(3^k*2^(9*N)) :=
        Nat.mul_le_mul_left _ (profile_bound N k)
      _ = Fintype.card ι*(m+1)*2^(9*N)*(3^k*m.choose (d-k)) := by ring
      _ ≤ Fintype.card ι*(m+1)*2^(9*N)*m.choose d :=
        Nat.mul_le_mul_left _ (choose_bound hd hk)
      _ < 2^k*m.choose d := Nat.mul_lt_mul_of_pos_right hc hp
  calc
    _ ≤ ∏ _ : ι × Row m d N k, 2^(m+1) := prod_le_prod' (fun i _ => hw i)
    _ = 2^((m+1)*Fintype.card (ι × Row m d N k)) := by rw [prod_const,card_univ,pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by decide) hrow

omit [Fintype ι] in
theorem combined_avoids {a : ι → Addresses N} {hk : k ≤ d} {V : Column m d}
    (h : avoids (combined a hk) V) (i : ι) : avoids (matrix (a i) hk) V := by
  intro s b L q w g z hs hr
  refine h ?_ hr
  intro c hc
  exact hs c (fun j => hc (i,j))

def simultaneous (a : ι → Addresses N) (hn : 8 ≤ N) : Finset ℕ :=
  chosen (combined (m:=N^3) a (cube_size hn).2.1)

theorem simultaneous_avoids (a : ι → Addresses N)
    (hn : 8 ≤ N) (h4 : 4*(N^3/4) = N^3) (hc : Fintype.card ι ≤ 2^(3*N)) :
    ∃ V : Column (N^3) (N^3/4), simultaneous a hn = V.val ∧
      ∀ i : ι, avoids (matrix (a i) (cube_size hn).2.1) V := by
  obtain ⟨hm,hk,_⟩ := cube_size hn
  have h₁ : N^3+1 ≤ (2^N)^3 := Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by decide)
  have h₂ : Fintype.card ι*(N^3+1)*2^(9*N) < 2^(16*N) := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc h₁))
    rw [←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨V,he,hV⟩ := chosen_avoids _ h4 hm (combined_volume a h4 hk h₂)
  exact ⟨V,he,combined_avoids hV⟩

theorem simultaneous_lower (a : ι → Addresses N) (hn : 8 ≤ N)
    (h4 : 4*(N^3/4) = N^3) (hc : Fintype.card ι ≤ 2^(3*N)) (i : ι)
    {K : ℚ} {w : ℤ} (hL : 8 ≤ L) (hk : (2:ℚ)^L ≤ K) (hw : 2 ≤ w)
    (hq : 2^q ≤ w.natAbs)
    (hr : RationalReading (a i) (indicator (simultaneous a hn)) K w b r) :
    N^2 * max L q < 2048*r*(b+max L q) := by
  obtain ⟨V,hV,ha⟩ := simultaneous_avoids a hn h4 hc
  rw [hV] at hr
  exact quadratic_lower _ hn V (ha i) (rational_to_grid hL hk hw hq hr)

end Simultaneous


theorem address_count {n : ℕ} (hn : 8 ≤ n) :
    Fintype.card (Equiv.Perm (Fin (3*n))) ≤ 2^(3*2^n) := by
  have h : 3*n^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have hs : 8*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
      rw [pow_succ 2]
      have he : 3*(n+1)^2 = 3*n^2 + 6*n + 3 := by ring
      rw [he]; omega
  have he : 3*n ≤ 2^(3*n) := Nat.lt_two_pow_self.le
  have hi : Function.Injective (fun p : Equiv.Perm (Fin (3*n)) => (p : Fin (3*n) → Fin (3*n))) :=
    fun p q he => Equiv.ext (congrFun he)
  apply Nat.le_trans (Fintype.card_le_of_injective _ hi)
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_trans (Nat.pow_le_pow_left he _)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    (by rw [show 3*n*(3*n) = 3*(3*n^2) by ring];omega)

theorem side_size {n : ℕ} (hn : 8 ≤ n) : 8 ≤ 2^n := by
  exact Nat.le_trans hn Nat.lt_two_pow_self.le

theorem cube_divisible {n : ℕ} (hn : 8 ≤ n) : 4*((2^n)^3/4) = (2^n)^3 := by
  have h : 4 ∣ (2^n)^3 := by
    rw [←pow_mul]
    exact pow_dvd_pow (2:ℕ) (show 2 ≤ n*3 by omega)
  exact Nat.mul_div_cancel' h

/-- A single table for every permutation of the 3n address bits, with
integer modulus at least two and rational tolerance denominator at least 256.
The address map is arbitrary for each permutation. -/
theorem all_bit_orders {n : ℕ} (hn : 8 ≤ n)
    (a : Equiv.Perm (Fin (3*n)) → Addresses (2^n))
    (i : Equiv.Perm (Fin (3*n))) {K : ℚ} {w : ℤ} (hL : 8 ≤ L)
    (hk : (2:ℚ)^L ≤ K) (hw : 2 ≤ w) (hq : 2^q ≤ w.natAbs)
    (hr : RationalReading (a i) (indicator (simultaneous a (side_size hn))) K w b r) :
    (2^n)^2 * max L q < 2048*r*(b+max L q) :=
  simultaneous_lower a (side_size hn) (cube_divisible hn) (address_count hn) i hL hk hw hq hr


/-- The coupled choice h = q+3n. No restriction is made on b. -/
theorem all_bit_orders_coupled {n : ℕ} (hn : 8 ≤ n)
    (a : Equiv.Perm (Fin (3*n)) → Addresses (2^n))
    (i : Equiv.Perm (Fin (3*n))) (hq : 0 < q)
    (hr : RationalReading (a i) (indicator (simultaneous a (side_size hn)))
      (2^(q+3*n)) (2^q) b r) :
    (2^n)^2 * (q+3*n) < 2048*r*(b+(q+3*n)) := by
  have hw : (2:ℤ) ≤ 2^q := by
    simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) hq
  simpa [max_eq_left (show q ≤ q+3*n by omega)] using
    all_bit_orders (q:=q) (L:=q+3*n) hn a i (by omega) (le_refl _) hw
      (by rw [Int.natAbs_pow];exact Nat.le_refl _) hr


/-- Little-endian binary digits with the range built into the type. -/
def pack : (n : ℕ) → (Fin n → Bool) → Fin (2^n)
 | 0, _ => ⟨0,by decide⟩
 | n+1, u =>
   let t := pack n (fun i => u i.succ)
   ⟨2*t.val + (if u 0 then 1 else 0), by rw [pow_succ]; split <;> omega⟩

theorem pack_injective (n : ℕ) : Function.Injective (pack n) := by
  induction n with
  | zero => intro x y _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    have e := congrArg Fin.val h
    simp only [pack] at e
    have h₀ : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at e ⊢ <;> omega
    rw [h₀] at e
    have ht : (fun i : Fin n => x i.succ) = (fun i => y i.succ) := by
      apply ih
      apply Fin.ext
      omega
    funext i
    exact Fin.cases h₀ (fun j => congrFun ht j) i

def slot {n : ℕ} (l : Fin 3) (j : Fin n) : Fin (3*n) :=
  ⟨l.val*n+j.val, by
    have := Nat.mul_le_mul_right n (show l.val ≤ 2 by omega)
    omega⟩

abbrev BitOrder (n : ℕ) := Equiv.Perm (Fin (3*n))

/-- Permute all address bits and group into three n-bit blocks. -/
def blocks {n : ℕ} (π : BitOrder n) : Addresses (2^n) :=
  fun l i => pack n (fun j => i.testBit (π (slot l j)).val)

theorem blocks_injective {n : ℕ} (hn : 0 < n) (π : BitOrder n)
    {i j : ℕ} (hi : i < (2^n)^3) (hj : j < (2^n)^3)
    (h : ∀ l, blocks π l i = blocks π l j) : i = j := by
  rw [←pow_mul,Nat.mul_comm n 3] at hi hj
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 3*n
  · let x := π.symm ⟨t,ht⟩
    let l : Fin 3 := ⟨x.val/n,(Nat.div_lt_iff_lt_mul hn).mpr x.isLt⟩
    let j' : Fin n := ⟨x.val%n,Nat.mod_lt _ hn⟩
    have hs : slot l j' = x := by
      apply Fin.ext
      change x.val/n*n + x.val%n = x.val
      rw [Nat.mul_comm,Nat.div_add_mod]
    have he := congrFun (pack_injective n (h l)) j'
    change i.testBit (π (slot l j')).val = j.testBit (π (slot l j')).val at he
    rw [hs, show π x = ⟨t,ht⟩ from π.apply_symm_apply _] at he
    exact he
  · have h' : 2^(3*n) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hi.trans_le h'),Nat.testBit_lt_two_pow (hj.trans_le h')]

def hardSupport (n : ℕ) (hn : 8 ≤ n) : Finset ℕ :=
  simultaneous (blocks (n:=n)) (side_size hn)

theorem hardSupport_size {n : ℕ} (hn : 8 ≤ n) :
    hardSupport n hn ⊆ range ((2^n)^3) ∧ (hardSupport n hn).card = (2^n)^3/4 := by
  obtain ⟨V,he,_⟩ := simultaneous_avoids (blocks (n:=n)) (side_size hn)
    (cube_divisible hn) (address_count hn)
  unfold hardSupport
  rw [he]
  exact mem_powersetCard.mp V.property

theorem hard_coupled {n : ℕ} (hn : 8 ≤ n) (π : BitOrder n)
    (hq : 0 < q)
    (hr : RationalReading (blocks π) (indicator (hardSupport n hn)) (2^(q+3*n)) (2^q) b r) :
    (2^n)^2 * (q+3*n) < 2048*r*(b+(q+3*n)) :=
  all_bit_orders_coupled hn blocks π hq hr

theorem hard_independent {n : ℕ} (hn : 8 ≤ n) (π : BitOrder n)
    {K : ℚ} {w : ℤ} (hL : 8 ≤ L) (hk : (2:ℚ)^L ≤ K) (hw : 2 ≤ w)
    (hq : 2^q ≤ w.natAbs)
    (hr : RationalReading (blocks π) (indicator (hardSupport n hn)) K w b r) :
    (2^n)^2 * max L q < 2048*r*(b+max L q) :=
  all_bit_orders hn blocks π hL hk hw hq hr



/-- A fibre table over the three permuted address blocks. -/
def fibre {n : ℕ} (π : BitOrder n) (T : Vec) (x y z : Fin (2^n)) : ℚ :=
  ∑ i ∈ range ((2^n)^3), if blocks π 0 i = x ∧ blocks π 1 i = y ∧ blocks π 2 i = z
    then (T i:ℚ) else 0

theorem fibre_at {n : ℕ} (hn : 0 < n) (π : BitOrder n) (T : Vec)
    {i : ℕ} (hi : i < (2^n)^3) :
    fibre π T (blocks π 0 i) (blocks π 1 i) (blocks π 2 i) = T i := by
  unfold fibre
  rw [sum_eq_single i]
  · simp
  · intro j hj hne
    apply if_neg
    rintro ⟨h₀,h₁,h₂⟩
    apply hne
    apply blocks_injective hn π (mem_range.mp hj) hi
    intro l
    have h : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases h with rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂
  · exact fun h => False.elim (h (mem_range.mpr hi))

/-- The matching upper bound uses integral output and no error, for the
same table in any of the bit orders. -/
theorem universal_upper {n : ℕ} (hn : 0 < n) (π : BitOrder n)
    (T : Vec) {K : ℚ} (hK : 0 < K) (w : ℤ) :
    RationalReading (blocks π) T K w 0 ((2^n)^2) := by
  rw [sq]
  let e : Fin (2^n * 2^n) ≃ Fin (2^n) × Fin (2^n) := finProdFinEquiv.symm
  let p : Tables (2^n) (2^n * 2^n) := fun j l u =>
    if l = 0 then (if (e j).1 = u then 1 else 0)
    else if l = 1 then (if (e j).2 = u then 1 else 0)
    else fibre π T (e j).1 (e j).2 u
  refine ⟨fun _ => 0,T,p,?_⟩
  intro i hi
  have he : output (blocks π) p i = (T i:ℚ) := by
    let j := e.symm (blocks π 0 i,blocks π 1 i)
    have hj : e j = (blocks π 0 i,blocks π 1 i) := e.apply_symm_apply _
    unfold output
    rw [sum_eq_single j]
    · simp [Fin.prod_univ_three,p,hj,fibre_at hn π T hi]
    · intro k _ hne
      have hne' : ¬ ((e k).1 = blocks π 0 i ∧ (e k).2 = blocks π 1 i) := by
        rintro ⟨hx,hy⟩
        exact hne (e.injective ((Prod.ext hx hy).trans hj.symm))
      by_cases h : (e k).1 = blocks π 0 i
      · have h' : (e k).2 ≠ blocks π 1 i := fun hh => hne' ⟨h,hh⟩
        simp [Fin.prod_univ_three,p,h']
      · simp [Fin.prod_univ_three,p,h]
    · simp
  simp only [he, pow_zero,one_mul,sub_self,Int.cast_zero,mul_zero,abs_zero]
  exact ⟨True.intro, div_nonneg zero_le_one hK.le⟩

theorem hard_coupled_window {n : ℕ} (hn : 8 ≤ n) (π : BitOrder n) (hq : 0 < q) :
    RationalReading (blocks π) (indicator (hardSupport n hn))
      (2^(q+3*n)) (2^q) 0 ((2^n)^2) ∧
    ∀ b r, RationalReading (blocks π) (indicator (hardSupport n hn))
      (2^(q+3*n)) (2^q) b r → (2^n)^2*(q+3*n) < 2048*r*(b+(q+3*n)) :=
  ⟨universal_upper (by omega) π _ (by positivity) _,fun _ _ => hard_coupled hn π hq⟩

end Cubic
end TensorLimits.Selection
