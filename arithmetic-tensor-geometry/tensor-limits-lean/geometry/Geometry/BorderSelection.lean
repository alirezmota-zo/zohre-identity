import Geometry.Selection
import Geometry.BorderGrid
import Mathlib.Algebra.Polynomial.Roots

/-!
# Cubic selection for complex border readings

Every integral coefficient identity on sums of integer products extends to
complex products by one-variable interpolation, and then to their Euclidean
closure by continuity. The concluding lower bound applies at all grid
depths and uses the same selected support as the rational theorem.
-/
namespace TensorLimits.BorderSelection
open TensorLimits.Selection TensorLimits.Obstruction
open Finset
noncomputable section
open scoped Classical

variable {ι R S : Type} [CommRing R] [CommRing S]
variable {n N m d b k r q L : ℕ}

/-- One free coordinate at a time suffices for the polynomial identity
principle. The other coordinates range over a mix of integers and complex
numbers in the induction. -/
theorem extend_identity [Fintype ι] (F : (ι → ℂ) → ℂ)
    (hp : ∀ u : ι → Polynomial ℂ, ∃ P : Polynomial ℂ,
      ∀ z : ℂ, P.eval z = F (fun i => (u i).eval z))
    (hi : ∀ v : ι → ℤ, F (fun i => v i) = 0) (y : ι → ℂ) : F y = 0 := by
  have aux (s : Finset ι) (v : ι → ℤ) :
      F (fun i => if i ∈ s then y i else (v i:ℂ)) = 0 := by
    induction s using Finset.induction_on generalizing v with
    | empty => simpa using hi v
    | @insert i s his ih =>
      let a := fun j => if j ∈ s then y j else (v j:ℂ)
      let u : ι → Polynomial ℂ := fun j =>
        if j = i then Polynomial.X else Polynomial.C (a j)
      obtain ⟨P,hP⟩ := hp u
      have hzero : P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        apply (Set.infinite_range_of_injective (Int.cast_injective (α:=ℂ))).mono
        rintro _ ⟨v',rfl⟩
        change P.eval (v':ℂ) = 0
        rw [hP]
        let t := fun j => if j = i then v' else v j
        convert ih t using 2
        funext j
        by_cases hj : j = i
        · subst j
          simp [u,his,t]
        · simp [u,hj,t,a]
      rw [hzero] at hP
      have ht := (hP (y i)).symm
      rw [Polynomial.eval_zero] at ht
      convert ht using 2
      funext j
      by_cases hj : j = i
      · subst j
        simp [u]
      · simp [u,hj,a]
  simpa using aux univ 0

def lineR (x : Vec) (y : ℕ → R) : List ℕ → ℕ → R
  | [], k => if k = 0 then 1 else 0
  | i::u, 0 => x i * lineR x y u 0
  | i::u, k+1 => x i * lineR x y u (k+1) + y i * lineR x y u k

def coeffR (x : Vec) (y : ℕ → R) : Form → ℕ → R
  | [], _ => 0
  | (c,u)::f,k => c * lineR x y u k + coeffR x y f k

theorem map_line (φ : R →+* S) (x : Vec) (y : ℕ → R) (u : List ℕ) (k : ℕ) :
    φ (lineR x y u k) = lineR x (fun i => φ (y i)) u k := by
  induction u generalizing k with
  | nil => simp [lineR,apply_ite φ]
  | cons i u ih => cases k <;> simp [lineR,ih]

theorem map_coeff (φ : R →+* S) (x : Vec) (y : ℕ → R) (f : Form) (k : ℕ) :
    φ (coeffR x y f k) = coeffR x (fun i => φ (y i)) f k := by
  induction f with
  | nil => simp [coeffR]
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    simp [coeffR,ih,map_line]

theorem int_line (x y : Vec) (u : List ℕ) (k : ℕ) :
    lineR x y u k = line x y u k := by
  induction u generalizing k with
  | nil => rfl
  | cons i u ih => cases k <;> simp [lineR,ih,line]

theorem int_coeff (x y : Vec) (f : Form) (k : ℕ) :
    coeffR x y f k = coeff x y f k := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    simp [coeffR,ih,coeff,int_line]

theorem continuous_line (x : Vec) (u : List ℕ) (k : ℕ) :
    Continuous (fun y : ℕ → ℂ => lineR x y u k) := by
  induction u generalizing k with
  | nil => exact continuous_const
  | cons i u ih =>
    cases k with
    | zero => exact continuous_const.mul (ih 0)
    | succ k => exact (continuous_const.mul (ih _)).add ((continuous_apply i).mul (ih k))

theorem continuous_coeff (x : Vec) (f : Form) (k : ℕ) :
    Continuous (fun y : ℕ → ℂ => coeffR x y f k) := by
  induction f with
  | nil => exact continuous_const
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    exact (continuous_const.mul (continuous_line x u k)).add ih

abbrev Slot (N r : ℕ) := Fin r × Fin 3 × Fin N

def cubic (a : Addresses N) (v : Slot N r → R) (i : ℕ) :=
  ∑ j : Fin r, ∏ l : Fin 3, v (j,l,a l i)

theorem map_cubic (φ : R →+* S) (a : Addresses N) (v : Slot N r → R) (i : ℕ) :
    φ (cubic a v i) = cubic a (fun j => φ (v j)) i := by simp [cubic]

theorem complex_coeff (a : Addresses N) (v : Slot N r → ℂ)
    (hk : k ≤ d) (hp : 0 < k) (c : Column m d → ℤ)
    (hc : kernel (matrix a hk) c) (x : Vec) {j : ℕ} (hj : r*(k-1) < j) :
    coeffR x (cubic a v) (polynomial c) j = 0 := by
  apply extend_identity (fun p => coeffR x (cubic a p) (polynomial c) j) _ _ v
  · intro u
    refine ⟨coeffR x (cubic a u) (polynomial c) j, fun z => ?_⟩
    have h := map_coeff (Polynomial.evalRingHom z) x (cubic a u) (polynomial c) j
    simp only [map_cubic] at h
    exact h
  · intro u
    let p : Fin r → Factors N := fun i l t => u (i,l,t)
    have h0 := atoms_specified a p hk hp c hc x j hj
    change coeff x (cubic a u) (polynomial c) j = 0 at h0
    have h := map_coeff (Int.castRingHom ℂ) x (cubic a u) (polynomial c) j
    rw [int_coeff,h0,map_zero] at h
    simp only [map_cubic] at h
    exact h.symm


def extract (a : Addresses N) (b : ℕ) (Y : Lifts.ArrayC (Fin N)) : ℕ → ℂ :=
  fun i => 2^b * Y (a 0 i) (a 1 i) (a 2 i)

theorem extract_product (a : Addresses N) (b : ℕ) (p : Lifts.Factors (Fin N) ℂ r) :
    ∃ v : Slot N r → ℂ, extract a b (Lifts.productMap p) = cubic a v := by
  let v : Slot N r → ℂ := fun j =>
    (if j.2.1 = 0 then 2^b else 1) * p j.1 j.2.1 j.2.2
  refine ⟨v,?_⟩
  funext i
  simp [extract,Lifts.productMap,cubic,Finset.mul_sum,Fin.prod_univ_three,v,mul_assoc]

/-- The same short integral matrix excludes complex border products.
Only the final output, after taking the limit, must lie on the grid. -/
theorem border_specified (a : Addresses N) (Y : Lifts.ArrayC (Fin N))
    (hy : Y ∈ closure (Set.range (Lifts.productMap (α:=Fin N) (r:=r))))
    (b : ℕ) (z : Vec) (hz : ∀ i, extract a b Y i = (z i:ℂ)) (hk : k ≤ d) (hp : 0 < k) :
    specified (m:=m) (matrix a hk) z (r*(k-1)) := by
  intro c hc x j hj
  let H : Lifts.ArrayC (Fin N) → ℂ := fun T => coeffR x (extract a b T) (polynomial c) j
  have hcont : Continuous H := (continuous_coeff x (polynomial c) j).comp
    (show Continuous (extract a b) by unfold extract; fun_prop)
  have ha : Set.range (Lifts.productMap (α:=Fin N) (r:=r)) ⊆ {T | H T = 0} := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨v,hv⟩ := extract_product a b p
    change coeffR x (extract a b _) (polynomial c) j = 0
    rw [hv]
    exact complex_coeff a v hk hp c hc x hj
  have hh : H Y = 0 := closure_minimal ha (isClosed_eq hcont continuous_const) hy
  unfold H at hh
  rw [funext hz] at hh
  have h := map_coeff (Int.castRingHom ℂ) x z (polynomial c) j
  change ((coeffR x z (polynomial c) j : ℤ) : ℂ) = coeffR x (fun i => (z i:ℂ)) (polynomial c) j at h
  rw [int_coeff,hh] at h
  exact Int.cast_injective (α:=ℂ) (h.trans (Int.cast_zero.symm))

theorem error_bound {K : ℚ} {T g z : Vec} {w : ℤ} {i : ℕ} {v : ℚ}
    (hk : (2:ℚ)^L ≤ K)
    (hz : 2^b*v = (z i:ℚ)) (he : |(T i:ℚ) - v - w*g i| ≤ 1/K) :
    2^L * (gridError b w T g z i).natAbs ≤ 2^b := by
  have hK : (0:ℚ) < K := lt_of_lt_of_le (by positivity) hk
  have hδ := (le_div_iff₀ hK).mp he
  have hε := le_trans (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) hδ
  have hnum : (gridError b w T g z i : ℚ) =
      2^b * ((T i:ℚ) - v - w * g i) := by
    simp only [gridError,plus,mult]
    push_cast
    rw [← hz]
    ring
  have hb : 2^L * |(gridError b w T g z i:ℚ)| ≤ (2:ℚ)^b := by
    rw [hnum,abs_mul,abs_of_pos (by positivity : 0 < (2:ℚ)^b)]
    calc
      _ = (2:ℚ)^b * (|(T i:ℚ) - v - w*g i| * 2^L) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hε (show (0:ℚ) ≤ 2^b by positivity)
  rw [← Int.cast_abs,← Nat.cast_natAbs] at hb
  exact_mod_cast hb

theorem lower (a : Addresses N) (hn : 8 ≤ N) (T : Lifts.Cube (Fin N))
    (V : Column (N^3) (N^3/4))
    (hV : avoids (matrix a (cube_size hn).2.1) V)
    (ht : ∀ i < N^3, T (a 0 i) (a 1 i) (a 2 i) = indicator V.val i)
    {K : ℚ} {w : ℤ} (hL : 8 ≤ L) (hk : (2:ℚ)^L ≤ K) (hw : 2 ≤ w) (hq : 2^q ≤ w.natAbs)
    (hr : Lifts.BorderReading T w K b r) :
    N^2 * max L q < 2048*r*(b+max L q) := by
  obtain ⟨Y,hY,hy⟩ := hr
  choose z g hz he using fun i => hY (a 0 i) (a 1 i) (a 2 i)
  have hc (i : ℕ) :
      extract a b (fun x y z => (Y x y z : ℂ)) i = (z i:ℂ) := by
    simpa only [extract,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast] using
      congrArg (fun t : ℚ => (t:ℂ)) (hz i)
  apply sharpen hn
  by_contra h
  apply hV (border_specified a _ hy b z hc (cube_size hn).2.1 (by omega))
    (b:=b) (L:=L) (q:=q) (w:=w) (g:=g)
  refine ⟨hL,hw,hq,Nat.le_of_not_lt h,?_⟩
  intro i hi
  exact error_bound hk (hz i) (by simpa only [ht i hi] using he i)


/-- The selected binary table with the address bits read in order π. -/
def hardCube (hn : 8 ≤ n) (π : BitOrder n) : Lifts.Cube (Fin (2^n)) :=
  fun x y z => if ∃ i ∈ hardSupport n hn,
      blocks π 0 i = x ∧ blocks π 1 i = y ∧ blocks π 2 i = z then 1 else 0

theorem hard_binary (hn : 8 ≤ n) (π : BitOrder n) (x y z : Fin (2^n)) :
    hardCube hn π x y z = 0 ∨ hardCube hn π x y z = 1 := by
  unfold hardCube
  split <;> simp

theorem hard_at (hn : 8 ≤ n) (π : BitOrder n) {i : ℕ} (hi : i < (2^n)^3) :
    hardCube hn π (blocks π 0 i) (blocks π 1 i) (blocks π 2 i) =
      indicator (hardSupport n hn) i := by
  have he : (∃ j ∈ hardSupport n hn, blocks π 0 j = blocks π 0 i ∧
      blocks π 1 j = blocks π 1 i ∧ blocks π 2 j = blocks π 2 i) ↔ i ∈ hardSupport n hn := by
    constructor
    · rintro ⟨j,hj,h₀,h₁,h₂⟩
      have hj' := mem_range.mp ((hardSupport_size hn).1 hj)
      have eq := blocks_injective (by omega : 0 < n) π hj' hi (by
        intro l
        have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
        rcases hl with rfl | rfl | rfl <;> assumption)
      exact eq ▸ hj
    · intro h
      exact ⟨i,h,rfl,rfl,rfl⟩
  simp only [hardCube,indicator,he]

theorem hard_border_independent (hn : 8 ≤ n) (π : BitOrder n)
    {K : ℚ} {w : ℤ} (hL : 8 ≤ L) (hk : (2:ℚ)^L ≤ K) (hw : 2 ≤ w)
    (hq : 2^q ≤ w.natAbs) (hr : Lifts.BorderReading (hardCube hn π) w K b r) :
    (2^n)^2 * max L q < 2048*r*(b+max L q) := by
  obtain ⟨V,he,hV⟩ := simultaneous_avoids (blocks (n:=n)) (side_size hn)
    (cube_divisible hn) (address_count hn)
  change hardSupport n hn = V.val at he
  exact lower (blocks π) (side_size hn) (hardCube hn π) V (hV π)
    (fun i hi => by rw [hard_at hn π hi,he]) hL hk hw hq hr

theorem hard_border_coupled (hn : 8 ≤ n) (π : BitOrder n) (hq : 0 < q)
    (hr : Lifts.BorderReading (hardCube hn π) (2^q) (2^(q+3*n)) b r) :
    (2^n)^2 * (q+3*n) < 2048*r*(b+(q+3*n)) := by
  have hw : (2:ℤ) ≤ 2^q := by
    simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) hq
  simpa [max_eq_left (show q ≤ q+3*n by omega)] using
    hard_border_independent (q:=q) (L:=q+3*n) hn π (by omega) (le_refl _) hw
      (by rw [Int.natAbs_pow];exact Nat.le_refl _) hr

theorem border_upper (T : Lifts.Cube (Fin N)) {K : ℚ} (hk : 1 < K) (w : ℤ) :
    Lifts.BorderReading T w K 0 (N^2) := by
  apply (Lifts.borderReading_iff (by simpa using hk)).mpr
  refine ⟨T,fun x y z => by simp,?_⟩
  simpa only [Fintype.card_fin] using (Lifts.cp_slice T).hasBorder

theorem hard_border_window (hn : 8 ≤ n) (π : BitOrder n) (hq : 0 < q) :
    Lifts.BorderReading (hardCube hn π) (2^q) (2^(q+3*n)) 0 ((2^n)^2) ∧
    ∀ b r, Lifts.BorderReading (hardCube hn π) (2^q) (2^(q+3*n)) b r →
      (2^n)^2 * (q+3*n) < 2048*r*(b+(q+3*n)) :=
  ⟨border_upper _ (one_lt_pow₀ (by norm_num) (by omega)) _, fun _ _ =>
    hard_border_coupled hn π hq⟩

end
end TensorLimits.BorderSelection

