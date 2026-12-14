import Geometry.Rates

/-! The limit in Proposition 3.1 for rational CP lifts, including
invariance under replacing the modulus by a positive power. -/
namespace TensorLimits.Lifts
noncomputable section
open Filter Topology
variable {α : Type} {S : Cube α} {w : ℤ} {m n r s : ℕ}

theorem Can.add (h : Can S w m r) (k : Can S w n s) : Can S w (m+n) (r*s) := by
  obtain ⟨A,ha,hr⟩ := h
  obtain ⟨B,hb,hs⟩ := k
  rw [Nat.mul_comm]
  refine ⟨_, ?_, (cp_kron hs hr).pullback (split α m n)⟩
  rw [power_add]
  intro x y z
  let a := split α m n x
  let b := split α m n y
  let c := split α m n z
  have h₁ := dvd_mul_of_dvd_left (hb a.1 b.1 c.1) (power S m a.2 b.2 c.2)
  have h₂ := dvd_mul_of_dvd_right (ha a.2 b.2 c.2) (B a.1 b.1 c.1)
  change w ∣ power S n a.1 b.1 c.1 * power S m a.2 b.2 c.2 - B a.1 b.1 c.1 * A a.2 b.2 c.2
  convert dvd_add h₁ h₂ using 1
  ring

theorem Can.repeat (h : Can S w m r) (v : ℕ) : Can S w (v*m) (r^v) := by
  induction v with
  | zero =>
    rw [zero_mul,pow_zero]
    exact ⟨power S 0,fun x y z => by simp,cp_one⟩
  | succ v ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.add h

variable [Fintype α]

theorem exists_rank (S : Cube α) (w : ℤ) (m : ℕ) : ∃ r, Can S w m r := by
  letI := Classical.choice (axis_fintype (α := α) m)
  exact ⟨_, power S m, fun x y z => by simp, cp_slice _⟩

open Classical in
def liftRank (S : Cube α) (w : ℤ) (m : ℕ) := Nat.find (exists_rank S w m)

theorem rank_can (S : Cube α) (w : ℤ) (m : ℕ) : Can S w m (liftRank S w m) := by
  classical
  exact Nat.find_spec (exists_rank S w m)

theorem Can.bound (h : Can S w m r) : liftRank S w m ≤ r := by
  classical
  exact Nat.find_min' (exists_rank S w m) h

theorem submultiplicative (S : Cube α) (w : ℤ) (m n : ℕ) :
    liftRank S w (m+n) ≤ liftRank S w m * liftRank S w n :=
  ((rank_can S w m).add (rank_can S w n)).bound

def root (S : Cube α) (w : ℤ) (m : ℕ) : ℝ := (liftRank S w m : ℝ) ^ (m:ℝ)⁻¹

def rate (S : Cube α) (w : ℤ) : ℝ := sInf {x : ℝ | ∃ m > 0, root S w m = x}

lemma rate_nonneg (S : Cube α) (w : ℤ) : 0 ≤ rate S w := by
  apply le_csInf
  · exact ⟨_,1,by decide,rfl⟩
  · rintro x ⟨m,_,rfl⟩
    exact Real.rpow_nonneg (by positivity) _

lemma rate_le_root (S : Cube α) (w : ℤ) (hm : 0 < m) : rate S w ≤ root S w m := by
  unfold rate
  refine csInf_le ?_ ⟨m,hm,rfl⟩
  refine ⟨0, ?_⟩
  rintro x ⟨j,_,rfl⟩
  exact Real.rpow_nonneg (by positivity) _

theorem rate_lt_iff {x : ℝ} (hx : 0 < x) : rate S w < x ↔ Below S w x := by
  constructor
  · intro h
    obtain ⟨_,⟨m,hm,rfl⟩,hr⟩ := exists_lt_of_csInf_lt
      (show {x : ℝ | ∃ m > 0, root S w m = x}.Nonempty from ⟨_,1,by decide,rfl⟩) h
    refine ⟨m,_,hm,rank_can S w m,?_⟩
    have hh := pow_lt_pow_left₀ hr (Real.rpow_nonneg (by positivity) _) hm.ne'
    rwa [root, Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at hh
  · rintro ⟨m,r,hm,hc,h⟩
    have hr : (liftRank S w m:ℝ) ≤ r := by exact_mod_cast hc.bound
    apply lt_of_le_of_lt (rate_le_root S w hm)
    by_contra! hn
    have hh := pow_le_pow_left₀ hx.le hn m
    rw [root, Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at hh
    exact (lt_of_le_of_lt hr h).not_ge hh

theorem rate_pow (S : Cube α) (w : ℤ) {q : ℕ} (hq : 0 < q) :
    rate S (w^q) = rate S w := by
  have he (x : ℝ) (hx : 0 < x) : rate S (w^q) < x ↔ rate S w < x := by
    rw [rate_lt_iff hx,rate_lt_iff hx,below_pow hq]
  rcases lt_trichotomy (rate S (w^q)) (rate S w) with h|h|h
  · exact False.elim (lt_irrefl _ ((he _ ((rate_nonneg _ _).trans_lt h)).mp h))
  · exact h
  · exact False.elim (lt_irrefl _ ((he _ ((rate_nonneg _ _).trans_lt h)).mpr h))

/-- A single strict certificate works at all sufficiently large lengths. -/
theorem Below.eventual {x : ℝ} (h : Below S w x) (hx : 0 < x) :
    ∃ N, ∀ n ≥ N, root S w n < x := by
  obtain ⟨m,r,hm,hc,hr⟩ := h
  have hp := pow_pos hx m
  let t : ℝ := (r:ℝ) / x^m
  have ht : t < 1 := (div_lt_one hp).mpr hr
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  let f (i : ℕ) : ℝ := liftRank S w i / x^i
  let B := 1 + ∑ i ∈ Finset.range m, f i
  have hf i : 0 ≤ f i := by dsimp [f]; positivity
  have hb : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hf i))
  have hb' : 0 < B := by linarith
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  have hu0 := ht0.trans_lt hu
  obtain ⟨v,hv⟩ := pow_unbounded_of_one_lt B ((one_lt_inv₀ hu0).mpr hu')
  refine ⟨(v+1)*m, fun n hn => ?_⟩
  let k := n/m
  let j := n%m
  have hj : j < m := Nat.mod_lt n hm
  have hk : v+1 ≤ k := (Nat.le_div_iff_mul_le hm).mpr hn
  have he : k*m+j = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
  have hfm : f j ≤ B := by
    have hl : f j ≤ ∑ i ∈ Finset.range m, f i :=
      Finset.single_le_sum (fun i _ => hf i) (Finset.mem_range.mpr hj)
    dsimp [B]
    linarith
  have hfk : f n ≤ t^k * f j := by
    have hcan := (hc.repeat k).add (rank_can S w j)
    rw [he] at hcan
    have hle : (liftRank S w n:ℝ) ≤ (r:ℝ)^k * liftRank S w j := by exact_mod_cast hcan.bound
    change (liftRank S w n:ℝ) / x^n ≤ _
    apply le_trans (div_le_div_of_nonneg_right hle (pow_pos hx n).le)
    dsimp only [t,f]
    rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, Nat.mul_comm m, he]
  have hkB : B < (u⁻¹)^k := hv.trans_le (pow_le_pow_right₀
    ((one_lt_inv₀ hu0).mpr hu').le (by omega))
  have hlt : f n < 1 := by
    apply lt_of_le_of_lt (hfk.trans (mul_le_mul (pow_le_pow_left₀ ht0 hu.le k)
      hfm (hf j) (pow_pos hu0 k).le))
    rw [inv_pow] at hkB
    simpa [mul_inv_cancel₀ (pow_pos hu0 k).ne'] using
      (mul_lt_mul_of_pos_left hkB (pow_pos hu0 k))
  have hn0 : 0 < n := (Nat.mul_pos (Nat.succ_pos v) hm).trans_le hn
  by_contra! hnx
  have hh := pow_le_pow_left₀ hx.le hnx n
  rw [root, Real.rpow_inv_natCast_pow (by positivity) hn0.ne'] at hh
  exact ((div_lt_one (pow_pos hx n)).mp hlt).not_ge hh

theorem tendsto_root (S : Cube α) (w : ℤ) :
    Tendsto (root S w) atTop (𝓝 (rate S w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx : 0 < rate S w + ε := add_pos_of_nonneg_of_pos (rate_nonneg _ _) hε
  obtain ⟨N,hN⟩ := ((rate_lt_iff hx).mp (lt_add_of_pos_right _ hε)).eventual hx
  refine ⟨N+1, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (rate_le_root S w (by omega)))]
  linarith [hN n (by omega)]

end
end TensorLimits.Lifts
