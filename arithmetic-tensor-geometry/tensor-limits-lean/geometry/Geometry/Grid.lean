import Geometry.Limit

/-!
# From grid readings to integral lifts

In the cubic rational-product model (1.1), strict separation of grid spacing
and tolerance makes every modular error zero. This file gives the exact
minimum over the entire range b < h, and the lower bound from an embedded
tensor power in Section 3. Factor counts include zero-padded decompositions.
-/
namespace TensorLimits.Lifts
noncomputable section

variable {α β : Type} {T : Cube α} {w : ℤ} {K : ℚ} {b h n q r m : ℕ}

/-- A rational output on the grid with a pointwise tolerance. The integer
u records the numerator and g the modular shift at this coordinate. -/
def Entry (t w : ℤ) (K : ℚ) (b : ℕ) (z : ℚ) : Prop :=
  ∃ u g : ℤ, (2 : ℚ)^b * z = u ∧ |(t : ℚ) - z - w * g| ≤ 1 / K

/-- The decomposition itself is exhibited, with no integrality assumption
on its factors. We permit an empty sum here and impose positivity in Coupled. -/
def Reading (T : Cube α) (w : ℤ) (K : ℚ) (b r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = r ∧
    ∃ (a c d : ι → α → ℚ), ∀ x y z,
      Entry (T x y z) w K b (∑ i, a i x * c i y * d i z)

def HasLift (T : Cube α) (w : ℤ) (r : ℕ) := ∃ A, Cong w T A ∧ CP A r

/-- Grid rigidity for arbitrary integer moduli and positive rational
accuracies with K strictly greater than 2^b. -/
theorem entry_iff {t : ℤ} {z : ℚ} (hk : (2:ℚ)^b < K) :
    Entry t w K b z ↔ ∃ a : ℤ, w ∣ t - a ∧ (a:ℚ) = z := by
  constructor
  · rintro ⟨u,g,hu,hg⟩
    let e := (2:ℤ)^b * (t - w*g) - u
    have he : (e:ℚ) = 2^b * (t - z - w*g : ℚ) := by
      dsimp [e]
      push_cast
      rw [← hu]
      ring
    have he' : |(e:ℚ)| < 1 := by
      have hK : 0 < K := lt_trans (by positivity) hk
      rw [he,abs_mul, abs_of_pos (show 0 < (2:ℚ)^b by positivity)]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg (by positivity)) ?_
      rw [← mul_div_assoc,mul_one]
      exact (div_lt_one hK).mpr hk
    have hz : e = 0 := by
      have : |e| < (1:ℤ) := by exact_mod_cast he'
      rw [abs_lt] at this
      omega
    have hz' : (t : ℚ) - z - w*g = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (show (2:ℚ)^b ≠ 0 by positivity)
      rw [← he, hz, Int.cast_zero]
    refine ⟨t-w*g,⟨g,by ring⟩,?_⟩
    push_cast
    linarith
  · rintro ⟨a,⟨g,hg⟩,rfl⟩
    have hK : 0 < K := lt_trans (by positivity) hk
    refine ⟨2^b*a,g,by push_cast; rfl,?_⟩
    have hh : (t:ℚ) - a = w*g := by exact_mod_cast hg
    rw [hh,sub_self,abs_zero]
    positivity

theorem reading_iff_lift (hk : (2:ℚ)^b < K) :
    Reading T w K b r ↔ HasLift T w r := by
  constructor
  · rintro ⟨ι,fi,hr,a,c,d,hp⟩
    choose A hA hZ using fun x y z => (entry_iff hk).mp (hp x y z)
    exact ⟨A,hA,ι,fi,hr,a,c,d,hZ⟩
  · rintro ⟨A,hA,ι,fi,hr,a,c,d,hp⟩
    exact ⟨ι,fi,hr,a,c,d,fun x y z =>
      (entry_iff hk).mpr ⟨A x y z, hA x y z, hp x y z⟩⟩

theorem dyadic_iff_lift (hb : b < h) :
    Reading T w (2^h) b r ↔ HasLift T w r :=
  reading_iff_lift (pow_lt_pow_right₀ (by norm_num) hb)

/-- The height n is the external side exponent. All estimates hold even
without requiring that the index type have exactly 2^n elements. -/
def Coupled (T : Cube α) (n q b r : ℕ) : Prop :=
  0 < q ∧ 0 < r ∧ Reading T (2^q) (2^(q+3*n)) b r

theorem coupled_iff_lift (hb : b < q+3*n) :
    Coupled T n q b r ↔ 0 < q ∧ 0 < r ∧ HasLift T (2^q) r := by
  rw [Coupled, dyadic_iff_lift hb]

theorem HasLift.pad {s : ℕ} (hr : HasLift T w r) (hrs : r ≤ s) :
    HasLift T w s := by
  obtain ⟨A,ha,hr⟩ := hr
  have hz : CP (α := α) 0 (s-r) :=
    ⟨Fin (s-r),inferInstance,by simp,0,0,0,by simp⟩
  exact ⟨A,ha, by simpa [Nat.add_sub_of_le hrs] using cp_add hr hz⟩

theorem HasLift.positive (hr : HasLift T w r) (hw : 2 ≤ w)
    (ht : ∃ x y z, T x y z = 1) : 0 < r := by
  obtain ⟨A,ha,ι,fi,hr,a,c,d,hp⟩ := hr
  obtain ⟨x,y,z,ht⟩ := ht
  by_contra! hn
  have hz : Fintype.card ι = 0 := by omega
  letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hz
  have he : A x y z = 0 := by simpa using hp x y z
  have hd := ha x y z
  rw [ht,he,sub_zero] at hd
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

section Minimum

variable [Fintype α]

theorem exists_lift (T : Cube α) (w : ℤ) : ∃ r, HasLift T w r :=
  ⟨_, T, fun x y z => by simp, cp_slice _⟩

open Classical in
def tableRank (T : Cube α) (w : ℤ) := Nat.find (exists_lift T w)

theorem tableRank_hasLift (T : Cube α) (w : ℤ) : HasLift T w (tableRank T w) := by
  classical
  exact Nat.find_spec (exists_lift T w)

theorem hasLift_iff : HasLift T w r ↔ tableRank T w ≤ r := by
  classical
  exact ⟨fun hr => Nat.find_min' (exists_lift T w) hr, (tableRank_hasLift T w).pad⟩

theorem tableRank_power (T : Cube α) (w : ℤ) (m : ℕ)
    [Fintype (Axis α m)] : tableRank (power T m) w = liftRank T w m :=
  Nat.le_antisymm (hasLift_iff.mp (rank_can T w m)) (Can.bound (tableRank_hasLift _ _))

theorem reading_iff_rank (hk : (2:ℚ)^b < K) :
    Reading T w K b r ↔ tableRank T w ≤ r := by
  rw [reading_iff_lift hk,hasLift_iff]

theorem coupled_iff_rank (hq : 0 < q) (hb : b < q+3*n) :
    Coupled T n q b r ↔ max 1 (tableRank T (2^q)) ≤ r := by
  rw [coupled_iff_lift hb,hasLift_iff,max_le_iff]
  omega

/-- Cost in the normalisation B = M(1 + b/h). -/
def budget (h b r : ℕ) : ℝ := (r:ℝ) * (1 + b / (h:ℝ))

theorem count_le_budget (h b r : ℕ) : (r:ℝ) ≤ budget h b r := by
  unfold budget
  rw [mul_add,mul_one]
  exact le_add_of_nonneg_right (by positivity)

def costs (T : Cube α) (n q : ℕ) : Set ℝ :=
  {v | ∃ b r, b < q+3*n ∧ Coupled T n q b r ∧ v = budget (q+3*n) b r}

/-- Even for the zero tensor, the required positive factor count is respected. -/
theorem coupled_minimum (T : Cube α) (n : ℕ) (hq : 0 < q) :
    IsLeast (costs T n q) (max 1 (tableRank T (2^q)) : ℕ) := by
  have h : 0 < q+3*n := by omega
  constructor
  · exact ⟨0,_,h,(coupled_iff_rank hq h).mpr (le_refl _), by simp [budget]⟩
  · rintro _ ⟨b,r,hb,hr,rfl⟩
    apply le_trans _ (count_le_budget _ _ _)
    exact_mod_cast (coupled_iff_rank hq hb).mp hr

/-- The exact lift minimum on any target carrying a one. -/
theorem coupled_minimum_nonzero (n : ℕ) (hq : 0 < q)
    (ht : ∃ x y z, T x y z = 1) :
    IsLeast (costs T n q) (tableRank T (2^q) : ℝ) := by
  have hw : (2:ℤ) ≤ 2^q := by
    simpa using pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (show 1 ≤ q from hq)
  have hh : 1 ≤ tableRank T (2^q) := (tableRank_hasLift T _).positive hw ht
  simpa [max_eq_right hh] using coupled_minimum T n hq

end Minimum

/-- At the threshold itself the output need not be integral. This is a
pointwise failure of rigidity, with no rank separation asserted. -/
theorem boundary_entry (w : ℤ) (hh : 0 < h) :
    Entry 0 w (2^h) h (1 / 2^h) ∧ ¬ ∃ a : ℤ, (a:ℚ) = 1 / 2^h := by
  constructor
  · refine ⟨1,0,?_,?_⟩
    · rw [mul_one_div, div_self (by positivity),Int.cast_one]
    · simp [abs_of_pos (show (0:ℚ) < 2^h by positivity)]
  · rintro ⟨a,ha⟩
    have h₁ : (0:ℚ) < a := by rw [ha]; positivity
    have h₂ : (a:ℚ) < 1 := by
      rw [ha]
      exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) hh.ne')
    have h₃ : 0 < a := by exact_mod_cast h₁
    have h₄ : a < 1 := by exact_mod_cast h₂
    omega

section Blocks

variable {S : Cube β} {v : ℤ}

/-- Three independent coordinate restrictions and reduction of the modulus.
The maps need not be injective. -/
theorem HasLift.restrict (ht : HasLift T w r) (hv : v ∣ w)
    (f g k : β → α) (he : ∀ x y z, T (f x) (g y) (k z) = S x y z) :
    HasLift S v r := by
  obtain ⟨A,hA,ι,fi,hr,a,c,d,hp⟩ := ht
  refine ⟨fun x y z => A (f x) (g y) (k z), ?_,ι,fi,hr,
    fun i => a i ∘ f,fun i => c i ∘ g,fun i => d i ∘ k,fun x y z => hp _ _ _⟩
  intro x y z
  rw [← he]
  exact hv.trans (hA _ _ _)

variable [Fintype β]

theorem rate_pow_le_rank (S : Cube β) (v : ℤ) (hm : 0 < m) :
    rate S v ^ m ≤ (liftRank S v m:ℝ) := by
  have hh := pow_le_pow_left₀ (rate_nonneg _ _) (rate_le_root S v hm) m
  rwa [root, Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at hh

/-- A coordinate block forces the full power of its asymptotic lift rate as
a lower bound at every positive length, for every multiple of the modulus. -/
theorem Reading.block_lower (ht : Reading T w K b r) (hk : (2:ℚ)^b < K)
    (hv : v ∣ w) (hm : 0 < m)
    (f g k : Axis β m → α) (he : ∀ x y z, T (f x) (g y) (k z) = power S m x y z) :
    rate S v ^ m ≤ (r:ℝ) := by
  have hr : Can S v m r := ((reading_iff_lift hk).mp ht).restrict hv f g k he
  apply le_trans (rate_pow_le_rank S v hm)
  exact_mod_cast hr.bound

theorem Coupled.block_lower (ht : Coupled T n q b r) (hb : b < q+3*n)
    (hm : 0 < m) (f g k : Axis β m → α)
    (he : ∀ x y z, T (f x) (g y) (k z) = power S m x y z) :
    rate S 2 ^ m ≤ budget (q+3*n) b r := by
  apply le_trans _ (count_le_budget _ _ _)
  exact ht.2.2.block_lower (pow_lt_pow_right₀ (by norm_num) hb)
    (dvd_pow_self _ ht.1.ne') hm f g k he

omit [Fintype β] in
theorem power_has_one (hs : ∃ x y z, S x y z = 1) (m : ℕ) :
    ∃ x y z, power S m x y z = 1 := by
  obtain ⟨x,y,z,he⟩ := hs
  induction m with
  | zero => exact ⟨(),(),(),rfl⟩
  | succ m ih =>
    obtain ⟨a,c,d,hh⟩ := ih
    exact ⟨(x,a),(y,c),(z,d),by simp [power,kron,he,hh]⟩

theorem power_minimum (hs : ∃ x y z, S x y z = 1) (m n : ℕ) (hq : 0 < q) :
    IsLeast (costs (power S m) n q) (liftRank S (2^q) m:ℝ) := by
  letI := Classical.choice (axis_fintype (α := β) m)
  rw [←tableRank_power]
  exact coupled_minimum_nonzero n hq (power_has_one hs m)

open Filter Topology in
/-- At fixed positive q, taking the m-th roots of the exact coupled minima
gives the same limit as the integral lift ranks modulo two. -/
theorem minimum_rate (hs : ∃ x y z, S x y z = 1) (hq : 0 < q) (n : ℕ → ℕ) :
    ∃ a : ℕ → ℝ, (∀ m, IsLeast (costs (power S m) (n m) q) (a m)) ∧
      Tendsto (fun m => a m ^ (m:ℝ)⁻¹) atTop (𝓝 (rate S 2)) := by
  refine ⟨fun m => liftRank S (2^q) m,fun m => power_minimum hs m _ hq,?_⟩
  have hh := tendsto_root S (2^q)
  rw [rate_pow S 2 hq] at hh
  exact hh

end Blocks
end
end TensorLimits.Lifts
