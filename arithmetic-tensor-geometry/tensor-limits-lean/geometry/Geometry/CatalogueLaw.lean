import Geometry.CatalogueSlots
import Geometry.CatalogueWindow

/-! Uniform finite estimates for lifting many blocks to the same
power of two. Zero ranks and empty powers are allowed. -/
namespace TensorLimits.Catalogue
open TensorLimits.Lifts Finset

variable {n m d r q : ℕ} {a : ℝ}

theorem poly_cost (ha : 0 ≤ a) (hd : 2 ≤ d) (hb : d ≤ n+2)
    (hr : (r:ℝ) < (d:ℝ)^a) (hm : d^m ≤ 2^n) (q : ℕ) :
    (cost r (d^2) m q : ℝ) ≤ (q:ℝ) * (((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q)) := by
  have hn : m ≤ n := by
    have hu := (Nat.pow_le_pow_left hd m).trans hm
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hu
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have h2 : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hx (i : ℕ) : (r:ℝ)^(m-i) ≤ ((2:ℝ)^n)^a := by
    calc
      _ ≤ ((d:ℝ)^a)^(m-i) := pow_le_pow_left₀ (by positivity) hr.le _
      _ ≤ ((d:ℝ)^a)^m := pow_le_pow_right₀ (Real.one_le_rpow h1 ha) (Nat.sub_le _ _)
      _ = ((d:ℝ)^m)^a := Real.rpow_pow_comm (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) ha
  have hy (i : ℕ) (hi : i < q) : (m.choose i:ℝ)*((d:ℝ)^2)^i ≤ ((n:ℝ)+2)^(3*q) := by
    have hc : (m.choose i:ℝ) ≤ ((n:ℝ)+2)^i := by
      exact_mod_cast (Nat.choose_le_pow m i).trans (Nat.pow_le_pow_left (by omega : m ≤ n+2) i)
    calc
      _ ≤ ((n:ℝ)+2)^i * (((n:ℝ)+2)^2)^i :=
        mul_le_mul hc (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _) _)
          (by positivity) (by positivity)
      _ = ((n:ℝ)+2)^(3*i) := by rw [← pow_mul,← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ h2 (by omega)
  rw [cost_formula,Nat.cast_sum]
  let B := ((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q)
  apply le_trans (b := ∑ _i ∈ range q, B)
  · apply sum_le_sum
    intro i hi
    push_cast
    rw [mul_comm (m.choose i:ℝ),mul_assoc]
    exact mul_le_mul (hx i) (hy i (mem_range.mp hi)) (by positivity) (by positivity)
  · simp [B]

theorem rank_sum {α ι : Type} [Fintype α] (s : Finset ι) (T : ι → Cube α)
    (w : ℤ) (B : ℝ) (h : ∀ i, (tableRank (T i) w : ℝ) ≤ B) :
    (tableRank (fun x y z => ∑ i ∈ s, T i x y z) w : ℝ) ≤ (s.card:ℝ)*B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : tableRank (0 : Cube α) w ≤ 0 :=
      hasLift_iff.mp ⟨0,fun _ _ _ => by simp,cp_zero⟩
    simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]
    exact_mod_cast h0
  | @insert i s hi ih =>
    let P : Cube α := fun x y z => ∑ j ∈ s, T j x y z
    have he : (fun x y z => ∑ j ∈ insert i s, T j x y z) = T i + P := by
      funext x y z
      simp [P,hi]
    obtain ⟨A,hA,ha⟩ := tableRank_hasLift (T i) w
    obtain ⟨D,hD,hd⟩ := tableRank_hasLift P w
    have hx : tableRank (T i + P) w ≤ tableRank (T i) w + tableRank P w := by
      apply hasLift_iff.mp
      refine ⟨A+D,?_,cp_add ha hd⟩
      intro x y z
      simp only [Pi.add_apply,add_sub_add_comm]
      exact dvd_add (hA _ _ _) (hD _ _ _)
    rw [he,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ B]
    have hx' : (tableRank (T i + P) w:ℝ) ≤ (tableRank (T i) w:ℝ) + tableRank P w := by exact_mod_cast hx
    exact hx'.trans (add_le_add (h i) ih)

theorem simplify_cost (n q : ℕ) (a : ℝ) (hq : q ≤ n) :
    (n:ℝ)*((q:ℝ)*(((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q))) ≤
      ((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q+2) := by
  have hq' : (q:ℝ) ≤ n := by exact_mod_cast hq
  have hq' : (q:ℝ) ≤ n := by exact_mod_cast hq
  have h : (n:ℝ)*q ≤ ((n:ℝ)+2)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith)
      (by positivity) (by positivity)
  calc
    _ = (((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q))*((n:ℝ)*q) := by ring
    _ ≤ (((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q))*(((n:ℝ)+2)^2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add]
end TensorLimits.Catalogue

/-! Integer comparisons from a sequence of strict rational lower approximants.
This reduction makes no assumption on the cost of producing the approximants. -/
namespace TensorLimits.Catalogue

def Approximates (f : ℕ → ℕ × ℕ) (a : ℝ) : Prop :=
  (∀ j, 0 < (f j).2 ∧ ((f j).1:ℝ) / (f j).2 < a) ∧
  ∀ x : ℝ, x < a → ∃ j, x < ((f j).1:ℝ) / (f j).2

def fromApprox (f : ℕ → ℕ × ℕ) : Test :=
  fun d r j => decide (r^(f j).2 ≤ d^(f j).1)

theorem test_correct {f : ℕ → ℕ × ℕ} {a : ℝ} (hf : Approximates f a) :
    Correct (fromApprox f) a := by
  intro d r hd
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hx := Real.log_pos hd'
  have eq (j : ℕ) : ((d:ℝ)^(((f j).1:ℝ)/(f j).2))^(f j).2 = (d:ℝ)^(f j).1 := by
    have h := (hf.1 j).1
    rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  simp only [fromApprox,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h⟩
    have hpow : (r:ℝ)^(f j).2 ≤ ((d:ℝ)^(((f j).1:ℝ)/(f j).2))^(f j).2 := by
      rw [eq]
      exact_mod_cast h
    refine lt_of_le_of_lt ?_ (Real.rpow_lt_rpow_of_exponent_lt hd' (hf.1 j).2)
    by_contra! h'
    exact (not_lt.mpr hpow) (pow_lt_pow_left₀ h' (by positivity) (hf.1 j).1.ne')
  · intro hr
    by_cases h0 : r = 0
    · subst r
      exact ⟨0,by rw [zero_pow (hf.1 0).1.ne']; exact Nat.zero_le _⟩
    have hl : Real.log r / Real.log d < a := by
      rw [div_lt_iff₀ hx,← Real.log_rpow (by positivity)]
      exact Real.log_lt_log (by positivity) hr
    obtain ⟨j,hj⟩ := hf.2 _ hl
    have hu : (r:ℝ) < (d:ℝ)^(((f j).1:ℝ)/(f j).2) := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity)]
      exact (div_lt_iff₀ hx).mp hj
    have hv := pow_le_pow_left₀ (by positivity) hu.le (f j).2
    rw [eq] at hv
    exact ⟨j,by exact_mod_cast hv⟩

end TensorLimits.Catalogue

/-! Matching outer exponents for the catalogue, uniformly in the
modulus window. The lower half admits arbitrary even moduli. -/
namespace TensorLimits.Catalogue
noncomputable section
open TensorLimits.Lifts TensorLimits.Extremal Finset
variable {n q : ℕ} {a g u : ℝ} {check : Test}

theorem power_lift {d r : ℕ} {P : Cube (Fin d)} (h : HasLift P 2 r) (m q : ℕ) :
    HasLift (power P m) (2^q) (cost r (d^2) m q) := by
  obtain ⟨A,hA,hr⟩ := h
  refine ⟨_,trunc_mod hA m q,trunc_cp hr ?_ m q⟩
  simpa using cp_slice (P - A)

theorem place_lift {d r : ℕ} {P : Cube (Fin d)} (hd : 0 < d) (h : HasLift P 2 r)
    (i : Fin n) (q : ℕ) :
    tableRank (block i ⟨d,P⟩) (2^q) ≤ cost r (d^2) (copies i d) q := by
  haveI : Nonempty (Axis (Fin d) (copies i d)) :=
    ⟨(pack d (copies i d)).symm ⟨0,by positivity⟩⟩
  rw [block_extension]
  exact hasLift_iff.mp (extend_lift (power_lift h (copies i d) q) (place i d))

theorem rank_block (ha : 0 ≤ a) (i : Fin n) (q : ℕ)
    (s : Item) (hc : Certified a s ∧ s.1 ≤ n+2) :
    (tableRank (block i s) (2^q) : ℝ) ≤
    (q:ℝ)*(((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q)) := by
  obtain ⟨d,P⟩ := s
  obtain ⟨⟨hd,_,r,h,hs⟩,hb⟩ := hc
  have hm : d^(copies i d) ≤ 2^n := (fits i d).trans (by
    unfold side; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have ht := place_lift (d:=d) (P:=P) (Nat.lt_of_lt_of_le (by decide) hd) h i q
  exact (Nat.cast_le.mpr ht).trans (poly_cost ha hd hb hs hm q)

theorem rank_upper (hc : Correct check a) (ha : 0 ≤ a) (hq : q ≤ n) :
    (tableRank (family check n) (2^q) : ℝ) ≤ ((2:ℝ)^n)^a * ((n:ℝ)+2)^(3*q+2) := by
  have ht := rank_sum univ (fun i : Fin n => block i (base check i)) (2^q) _
    (fun i => rank_block ha i q _ (base_cert hc i))
  rw [card_univ,Fintype.card_fin] at ht
  exact ht.trans (simplify_cost n q a hq)

theorem rank_comparison {α : Type} [Fintype α] (T : Cube α) (w : ℤ) :
    borderTable T w ≤ tableRank T w := by
  obtain ⟨A,hA,ha⟩ := tableRank_hasLift T w
  exact borderLift_iff.mp ⟨A,hA,ha.hasBorder⟩

def Bounds (T : ∀ n : ℕ, Cube (Fin (2^n))) (a : ℝ) :=
  ∀ g u : ℝ, 0 < g → g < a → a < u → ∃ n₀, ∀ n ≥ n₀,
    (∀ w : ℤ, 2 ∣ w → ((2:ℝ)^n)^g < (borderTable (T n) w : ℝ) ∧
      borderTable (T n) w ≤ tableRank (T n) w) ∧
    ∀ q, Window n q →
      (tableRank (T n) (2^q) : ℝ) ≤ ((2:ℝ)^n)^u ∧
      IsLeast (costs (T n) n q) (tableRank (T n) (2^q) : ℝ) ∧
      IsLeast (borderCosts (T n) n q) (borderTable (T n) (2^q) : ℝ)

theorem uniform_bounds (hc : Correct check a) (he : a ≤ alpha) : Bounds (family check) a := by
  intro g u hg hga hau
  obtain ⟨n₁,h₁⟩ := certified_lower (contains hc) hg hga he
  obtain ⟨n₂,h₂⟩ := absorb hau
  refine ⟨n₁+n₂,?_⟩
  intro n hn
  have hl (w : ℤ) (hw : 2 ∣ w) :
      ((2:ℝ)^n)^g < (borderTable (family check n) w : ℝ) := by
    have hk : (2:ℚ)^0 < 2 := by norm_num
    exact h₁ n (by omega) w hw 0 _ 2 hk ((borderReading_iff hk).mpr
      (borderTable_lift _ _))
  refine ⟨fun w hw => ⟨hl w hw,rank_comparison _ _⟩,?_⟩
  intro q hq
  have hpos : 0 < q := hq.1
  have hb : 1 ≤ borderTable (family check n) (2^q) := by
    have hx : (0:ℝ) < borderTable (family check n) (2^q) :=
      lt_trans (by positivity) (hl _ (dvd_pow_self _ hpos.ne'))
    exact_mod_cast hx
  have hr := hb.trans (rank_comparison _ _)
  refine ⟨(rank_upper hc (hg.trans hga).le hq.le).trans (h₂ n (by omega) q hq),?_,?_⟩
  · simpa only [max_eq_right hr] using coupled_minimum (family check n) n hpos
  · simpa only [max_eq_right hb] using border_minimum (family check n) n hpos

theorem approximation_family {f : ℕ → ℕ × ℕ} (hf : Approximates f a) (he : a ≤ alpha) :
    (∀ n, IsBinary (family (fromApprox f) n)) ∧
      ContainsCertificates (family (fromApprox f)) a ∧ Bounds (family (fromApprox f)) a :=
  ⟨family_binary (test_correct hf),contains (test_correct hf),uniform_bounds (test_correct hf) he⟩

/-- The mathematical statement, for every real exponent in the range.
For computational claims the supplied test must also be effective. -/
theorem prescribed_family (a : ℝ) (_ha : 1 < a) (he : a ≤ alpha) :
    ∃ T : ∀ n, Cube (Fin (2^n)), (∀ n, IsBinary (T n)) ∧
      ContainsCertificates T a ∧ Bounds T a :=
  ⟨family (oracle a),family_binary (oracle_correct a),contains (oracle_correct a),
    uniform_bounds (oracle_correct a) he⟩
end
end TensorLimits.Catalogue

/-! An integer-only comparison for the exponent 2 / √3. -/
namespace TensorLimits.Catalogue
open TensorLimits.Extremal TensorLimits.Persistence TensorLimits.Lifts

def gammaApprox (j : ℕ) : ℕ × ℕ :=
  let (u,v) := Nat.unpair j
  if 0 < v ∧ 3*(u*u) < 4*(v*v) then (u,v) else (0,1)

theorem gamma_approx : Approximates gammaApprox gamma := by
  constructor
  · intro j
    unfold gammaApprox
    obtain ⟨u,v,h⟩ : ∃ u v, Nat.unpair j = (u,v) := ⟨_,_,rfl⟩
    rw [h]
    dsimp only
    split
    · rename_i hlt
      refine ⟨hlt.1,?_⟩
      change (u:ℝ) / v < 2 / Real.sqrt 3
      have hv := hlt.1
      rw [lt_div_iff₀ (by positivity)]
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num),div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity),mul_comm _ (3:ℝ),sq (u:ℝ),sq (v:ℝ),
        show (2:ℝ)^2 = 4 by norm_num]
      exact_mod_cast hlt.2
    · refine ⟨by decide,?_⟩
      simp [gamma]
  · intro x hx
    have hg : 0 < gamma := by unfold gamma; positivity
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hx hg)
    have hp : 0 < (q:ℝ) := (le_max_right _ _).trans_lt hq
    have hn : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hp)
    have hr : (q:ℝ) = (q.num.toNat:ℝ) / q.den := by
      rw [Rat.cast_def,← Int.cast_natCast q.num.toNat,Int.toNat_of_nonneg hn.le]
    rw [hr] at hq hq'
    have hu : 0 < q.num.toNat := by omega
    have h := below_of_real hu q.den_pos hq'
    refine ⟨Nat.pair q.num.toNat q.den,?_⟩
    unfold gammaApprox
    rw [Nat.unpair_pair]
    dsimp only
    unfold TensorLimits.Persistence.Below at h
    rw [if_pos h]
    exact (le_max_left _ _).trans_lt hq

def gammaFamily := family (fromApprox gammaApprox)

theorem gamma_binary (n : ℕ) : IsBinary (gammaFamily n) :=
  family_binary (test_correct gamma_approx) n

theorem gamma_contains : ContainsCertificates gammaFamily gamma :=
  contains (test_correct gamma_approx)

theorem gamma_bounds (test : FiniteTest .ordinary) : Bounds gammaFamily gamma :=
  uniform_bounds (test_correct gamma_approx) (gamma_le_alpha test)

end TensorLimits.Catalogue
