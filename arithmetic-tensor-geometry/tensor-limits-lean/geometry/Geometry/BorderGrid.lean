import Geometry.Descent
import Geometry.Grid

/-!
# Border readings below the grid threshold

The grid is rational by definition. Membership is taken in the complex
Euclidean closure with no bound on the parameters of the approximants.
-/

noncomputable section
namespace TensorLimits.Lifts

variable {α β : Type} {T S : Cube α} {w : ℤ} {K : ℚ} {b r n q m s : ℕ}

def BorderReading (T : Cube α) (w : ℤ) (K : ℚ) (b r : ℕ) : Prop :=
  ∃ Z : α → α → α → ℚ, (∀ x y z, Entry (T x y z) w K b (Z x y z)) ∧
    (fun x y z => (Z x y z : ℂ)) ∈ closure (Set.range (productMap (α:=α) (r:=r)))

def BorderCoupled (T : Cube α) (n q b r : ℕ) :=
  0 < q ∧ 0 < r ∧ BorderReading T (2^q) (2^(q+3*n)) b r

def BorderLift (T : Cube α) (w : ℤ) (r : ℕ) : Prop :=
  ∃ A, Cong w T A ∧ HasBorder A r

theorem borderReading_iff (hk : (2:ℚ)^b < K) :
    BorderReading T w K b r ↔ BorderLift T w r := by
  constructor
  · rintro ⟨Z,hz,hc⟩
    choose A ha he using fun i j k => (entry_iff hk).mp (hz i j k)
    refine ⟨A,ha,?_⟩
    unfold HasBorder toC
    simpa only [← he, Rat.cast_intCast] using hc
  · rintro ⟨A,ha,hc⟩
    exact ⟨fun x y z => ↑(A x y z), fun x y z =>
      (entry_iff hk).mpr ⟨A x y z,ha x y z,rfl⟩, by
        simpa only [Rat.cast_intCast] using hc⟩

theorem HasBorder.pad (h : HasBorder T r) (hrs : r ≤ s) : HasBorder T s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hrs
  apply closure_mono _ h
  rintro _ ⟨p,rfl⟩
  refine ⟨Fin.append p (fun _ => 0), ?_⟩
  funext i j l
  simp [productMap, Fin.sum_univ_add]

theorem HasBorder.zero (h : HasBorder T 0) : T = 0 := by
  have ht : toC T ∈ ({0} : Set (ArrayC α)) := by
    refine closure_minimal ?_ isClosed_singleton h
    rintro _ ⟨p,rfl⟩
    change productMap p = 0
    funext x y z
    simp [productMap]
  have he : toC T = 0 := ht
  funext x y z
  simpa [toC] using congrFun (congrFun (congrFun he x) y) z

theorem BorderLift.pad (h : BorderLift T w r) (hrs : r ≤ s) : BorderLift T w s := by
  obtain ⟨A,hA,hb⟩ := h
  exact ⟨A,hA,hb.pad hrs⟩

theorem BorderLift.positive (h : BorderLift T w r) (hw : 2 ≤ w)
    (ht : ∃ x y z, T x y z = 1) : 0 < r := by
  obtain ⟨A,hA,hb⟩ := h
  obtain ⟨x,y,z,ht⟩ := ht
  by_contra! hz
  have he : r = 0 := by omega
  subst r
  have hd := hA x y z
  simp [ht,hb.zero] at hd
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem HasBorder.restrict (h : HasBorder T r) (f g k : β → α) :
    HasBorder (fun x y z => T (f x) (g y) (k z)) r := by
  let P : ArrayC α → ArrayC β := fun U x y z => U (f x) (g y) (k z)
  have hc : Continuous P := by unfold P; fun_prop
  have hi : P '' Set.range (productMap (α:=α) (r:=r)) ⊆
      Set.range (productMap (α:=β) (r:=r)) := by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    refine ⟨fun i t x => p i t (if t = 0 then f x else if t = 1 then g x else k x),?_⟩
    funext x y z
    simp [P,productMap]
  exact closure_mono hi (image_closure_subset_closure_image hc ⟨_,h,rfl⟩)

theorem BorderLift.restrict {S : Cube β} {w' : ℤ} (h : BorderLift T w r)
    (hd : w' ∣ w) (f g k : β → α) (he : ∀ x y z, T (f x) (g y) (k z) = S x y z) :
    BorderLift S w' r := by
  obtain ⟨A,hA,hb⟩ := h
  refine ⟨_,?_,hb.restrict f g k⟩
  intro x y z
  rw [← he]
  exact hd.trans (hA _ _ _)

section Minimum
variable [Fintype α]

theorem border_table_exists (T : Cube α) (w : ℤ) : ∃ r, BorderLift T w r :=
  ⟨_,T,fun x y z => by simp,(cp_slice _).hasBorder⟩

open Classical in
def borderTable (T : Cube α) (w : ℤ) := Nat.find (border_table_exists T w)

theorem borderTable_lift (T : Cube α) (w : ℤ) : BorderLift T w (borderTable T w) := by
  classical
  exact Nat.find_spec (border_table_exists T w)

theorem borderLift_iff : BorderLift T w r ↔ borderTable T w ≤ r := by
  classical
  exact ⟨fun h => Nat.find_min' (border_table_exists T w) h, (borderTable_lift T w).pad⟩

theorem borderTable_power (T : Cube α) (w : ℤ) (m : ℕ) [Fintype (Axis α m)] :
    borderTable (power T m) w = borderRank T w m :=
  Nat.le_antisymm (borderLift_iff.mp (border_can T w m)) (CanBorder.bound (borderTable_lift _ _))

theorem borderCoupled_iff (hq : 0 < q) (hb : b < q+3*n) :
    BorderCoupled T n q b r ↔ max 1 (borderTable T (2^q)) ≤ r := by
  rw [BorderCoupled,borderReading_iff (pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 2) hb),
    borderLift_iff,max_le_iff]
  omega

def borderCosts (T : Cube α) (n q : ℕ) : Set ℝ :=
  {v | ∃ b r, b < q+3*n ∧ BorderCoupled T n q b r ∧ v = budget (q+3*n) b r}

theorem border_minimum (T : Cube α) (n : ℕ) (hq : 0 < q) :
    IsLeast (borderCosts T n q) (max 1 (borderTable T (2^q)) : ℕ) := by
  have hh : 0 < q+3*n := by omega
  constructor
  · exact ⟨0,_,hh,(borderCoupled_iff hq hh).mpr (le_refl _),by simp [budget]⟩
  · rintro _ ⟨b,r,hb,hr,rfl⟩
    apply le_trans _ (count_le_budget _ _ _)
    exact_mod_cast (borderCoupled_iff hq hb).mp hr

theorem border_minimum_nonzero (n : ℕ) (hq : 0 < q)
    (ht : ∃ x y z, T x y z = 1) :
    IsLeast (borderCosts T n q) (borderTable T (2^q) : ℝ) := by
  have hw : (2:ℤ) ≤ 2^q := by
    simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show 1 ≤ q from hq)
  have hh : 1 ≤ borderTable T (2^q) := (borderTable_lift T _).positive hw ht
  simpa [max_eq_right hh] using border_minimum T n hq

end Minimum

/-- Embedded powers force the same asymptotic rate on every real grid
output in the complex border model as on ordinary rational readings. -/
theorem BorderReading.block_lower [Fintype β] {S : Cube β} {v : ℤ}
    (h : BorderReading T w K b r) (hk : (2:ℚ)^b < K)
    (hv : v ∣ w) (hm : 0 < m) (f g k : Axis β m → α)
    (he : ∀ x y z, T (f x) (g y) (k z) = power S m x y z) :
    rate S v ^ m ≤ (r:ℝ) := by
  have hr : CanBorder S v m r := ((borderReading_iff hk).mp h).restrict hv f g k he
  exact le_trans (rate_pow_le_borderRank S v hm) (by exact_mod_cast hr.bound)

theorem BorderCoupled.block_lower [Fintype β] {S : Cube β}
    (h : BorderCoupled T n q b r) (hb : b < q+3*n)
    (hm : 0 < m) (f g k : Axis β m → α)
    (he : ∀ x y z, T (f x) (g y) (k z) = power S m x y z) :
    rate S 2 ^ m ≤ budget (q+3*n) b r := by
  apply le_trans _ (count_le_budget _ _ _)
  exact h.2.2.block_lower (pow_lt_pow_right₀ (by norm_num) hb)
    (dvd_pow_self _ h.1.ne') hm f g k he

end TensorLimits.Lifts
