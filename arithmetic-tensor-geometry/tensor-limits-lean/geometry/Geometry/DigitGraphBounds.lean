import Geometry.DigitGraphCells
import Geometry.DigitGraphMax

/-! Fitting the two reading arrays in the same vertex, precision and
depth budgets. The multiplicative loss depends only on w and K. -/
namespace TensorLimits.DigitGraph
noncomputable section

theorem from_seed (D S b r d h : ℕ) (w : ℤ) (K : ℚ)
    (hs : 4 ≤ S) (hd : 1 ≤ d) (hw : 2 ≤ w)
    (hh : 0 < h) (hk : 0 < K) (hK : (w : ℚ)*K ≤ 2^h)
    (seed : ∀ R C : ℕ, 0 < C → R+C+1 ≤ S →
      (∀ j : ℕ, j < C → ∀ p : Seeds.Tree j, d*p.den ≤ r) →
      Attained D S (min D (R*C)) b r w K) :
    ∃ m, scale D S b r ≤ (d+2)*(21+6*h)*m ∧ Attained D S m b r w K := by
  obtain ⟨R,C,L,hc,h₁,h₂,hr,he,hN⟩ := Precision.combined_cells D S b r d h hs hh
  refine ⟨min D (max (R*C) (R*L)),?_,?_⟩
  · unfold scale
    rw [Nat.mul_assoc (d+2)]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ hN)
    by_cases h' : D ≤ S*(min b r + min S (2+r/d).log2)
    · rw [Nat.min_eq_left h',Nat.add_mul]
      omega
    rw [Nat.min_eq_right (Nat.le_of_not_ge h'), Nat.mul_left_comm]
    apply Nat.le_trans (Nat.min_le_right _ _)
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add]
    exact Nat.add_le_add (by rw [Nat.add_mul]; omega) (Precision.logloss r d S hd)
  · rcases le_total (R*C) (R*L) with hm|hm
    · rw [max_eq_right hm]
      exact precision_attained D S R L b r (by omega) hw hh hk hK he
    · rw [max_eq_left hm]
      exact seed R C hc h₁ (fun _ hj p => Nat.le_trans (Seeds.depth_bound hj d p) hr)

private theorem oddPart (w : ℤ) (hw : 0 < w) : ∃ (d : ℕ) (u : ℤ), u%2=1 ∧ w = 2^d*u := by
  by_cases h : w%2 = 1
  · exact ⟨0,w,h,by simp⟩
  · obtain ⟨d,u,hu,he⟩ := oddPart (w/2) (by omega)
    refine ⟨d+1,u,hu,?_⟩
    rw [pow_succ',mul_assoc,← he]
    omega
termination_by w.natAbs
decreasing_by omega

theorem choose_constants (w : ℤ) (K : ℚ) (hw : 2 ≤ w) (he : w%2 = 0) :
    ∃ (d h : ℕ) (u : ℤ), 1 ≤ d ∧ u%2=1 ∧ w = 2^d*u ∧ 0 < h ∧ (w:ℚ)*K ≤ 2^h := by
  obtain ⟨d,u,hu,hwu⟩ := oddPart w (by omega)
  obtain ⟨h,hh⟩ := exists_nat_gt ((w:ℚ)*K)
  refine ⟨d,h+1,u,?_,hu,hwu,Nat.succ_pos _,?_⟩
  · by_contra! hd
    have : d = 0 := by omega
    simp [this] at hwu
    omega
  · apply hh.le.trans
    have hpow : h+1 < 2^(h+1) := Nat.lt_two_pow_self
    exact_mod_cast (show h ≤ 2^(h+1) by omega)

end
end TensorLimits.DigitGraph
