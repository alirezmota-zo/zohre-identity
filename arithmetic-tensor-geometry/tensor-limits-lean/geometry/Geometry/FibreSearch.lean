import Geometry.FibreUnion

/-!
# An integer search for both halves of the Boolean prediction window

At a fixed budget, testing the largest allowed advantage suffices.
The positive part of twice the excess hit count is an integer, and
squaring it removes both the square root and the real quantifier.
-/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Tails Finset

private lemma threshold_eta (D A B : ℕ) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ (B:ℝ)*(η^2*D) ≤ A ∧
      (min (4*D*A) (B*D^2):ℕ) = (B:ℝ)*(2*η*D)^2 := by
  let x : ℝ := (min (4*D*A) (B*D^2):ℕ)
  have hx : 0 < x := by unfold x; positivity
  have h₁ : x ≤ 4*D*(A:ℝ) := by unfold x; exact_mod_cast min_le_left _ _
  have h₂ : x ≤ B*(D:ℝ)^2 := by unfold x; exact_mod_cast min_le_right _ _
  let η := Real.sqrt (x/B) / (2*D)
  have he : x = (B:ℝ)*(2*η*D)^2 := by
    rw [show 2*η*D = Real.sqrt (x/B) by unfold η; field_simp,Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨η,by unfold η; positivity,?_,?_,he⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_left _ (show 0 < 4*B*(D:ℝ)^2 by positivity)
    linarith only [he,h₂]
  · apply le_of_mul_le_mul_left _ (show 0 < 4*(D:ℝ) by positivity)
    linarith only [he,h₁]

def thresholdCheck {n : ℕ} (T : Input n → Bool) (A B r v : ℕ) : Prop :=
  A = 0 ∨ ∃ s : Fin (r/v+1), max 1 s.val*v ≤ r ∧
    ∃ C : Code n s.val, Legal C ∧ Standard C ∧
      min (4*2^n*A) (B*(2^n)^2) ≤ B*(2*hits (eval C) T - 2^n)^2

instance {n : ℕ} (T : Input n → Bool) (A B r v : ℕ) :
    Decidable (thresholdCheck T A B r v) := by
  letI {s : ℕ} (C : Code n s) : Decidable (Legal C) := by unfold Legal; infer_instance
  letI {s : ℕ} (C : Code n s) : Decidable (Standard C) := by unfold Standard Basis; infer_instance
  unfold thresholdCheck
  infer_instance

private lemma threshold_iff {n A B r v : ℕ} (T : Input n → Bool) (hB : 0 < B) (hv : 0 < v) :
    thresholdCheck T A B r v ↔
      ∀ η : ℝ, 0 < η → η ≤ 1/2 → (B:ℝ) * (η^2*2^n) ≤ A →
        ∃ s, max 1 s*v ≤ r ∧ CircuitAt T η s := by
  have hd : 0 < (2:ℕ)^n := by positivity
  constructor
  · intro h η hη he ha
    rcases h with h|⟨s,hs,C,hC,hS,hh⟩
    · subst A
      rw [Nat.cast_zero] at ha
      exact (not_lt_of_ge ha (by positivity)).elim
    refine ⟨s.val,hs,C,hC,hS,?_⟩
    let H := hits (eval C) T
    have hu : (B:ℝ)*(2*η*2^n)^2 ≤ (min (4*2^n*A) (B*(2^n)^2):ℕ) := by
      push_cast
      refine le_min ?_ ?_
      · linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4*(2:ℝ)^n)]
      · have hb : 2*η*2^n ≤ 2^n := by
          simpa using (mul_le_mul_of_nonneg_right (show 2*η ≤ 1 by linarith)
            (by positivity : 0 ≤ (2:ℝ)^n))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    have hh' : ((min (4*2^n*A) (B*(2^n)^2):ℕ):ℝ) ≤ B*((2*H-2^n:ℕ):ℝ)^2 := by
      exact_mod_cast hh
    have hk := le_of_sq_le_sq (le_of_mul_le_mul_left (hu.trans hh')
      (by positivity : (0:ℝ) < B)) (by positivity)
    by_cases hh0 : 2^n ≤ 2*H
    · rw [Nat.cast_sub hh0] at hk
      push_cast at hk
      change (1/2+η)*2^n ≤ (H:ℝ)
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hh0), Nat.cast_zero] at hk
      exact (not_lt_of_ge hk (by positivity)).elim
  · intro h
    by_cases hz : A = 0
    · exact Or.inl hz
    obtain ⟨η,hη,he,ha,hu⟩ := threshold_eta _ A B hd (by omega) hB
    rw [Nat.cast_pow, Nat.cast_ofNat] at ha hu
    obtain ⟨s,hs,C,hC,hS,hh⟩ := h η hη he ha
    have hs' : s ≤ r/v :=
      (Nat.le_div_iff_mul_le hv).mpr ((Nat.mul_le_mul_right v (le_max_right _ _)).trans hs)
    refine Or.inr ⟨⟨s,by omega⟩,hs,C,hC,hS,?_⟩
    let H := hits (eval C) T
    have hH : (2:ℝ)*H ≤ ((2*H-2^n:ℕ):ℝ)+2^n := by
      exact_mod_cast (show 2*H ≤ (2*H-2^n)+2^n by omega)
    have hv' : 2*η*2^n ≤ ((2*H-2^n:ℕ):ℝ) := by
      change (1/2+η)*2^n ≤ (H:ℝ) at hh
      linarith
    have hsq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hv' 2) (show (0:ℝ) ≤ B by positivity)
    exact_mod_cast (le_trans hu.le hsq)


variable {n : ℕ}

def FibreChecked (T : Input n → Bool) : Prop :=
  Checked T ∧
  (∀ d : Fin (n.log2+1),
    thresholdCheck T (2^d.val * (n.log2/8)) 4096 (8*2^d.val) 1) ∧
  (∀ d : Fin (n+1), n.log2 ≤ d.val →
    thresholdCheck T (2^d.val) 16384 (32*2^d.val) (d.val+1))

instance (T : Input n → Bool) : Decidable (FibreChecked T) := by
  unfold FibreChecked
  infer_instance

theorem fibre_checked_iff (T : Input n → Bool) : FibreChecked T ↔
    Checked T ∧ (∀ d ≤ n.log2, LitOK d (n.log2/8) T) ∧
      (∀ d, n.log2 ≤ d → d ≤ n → MajOK d T) := by
  constructor
  · rintro ⟨h,hL,hM⟩
    refine ⟨h,?_,?_⟩
    · intro d hd
      have hh := (threshold_iff T (by decide : 0 < 4096) (by decide : 0 < 1)).mp
        (hL ⟨d,by omega⟩)
      simpa only [LitOK,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_one] using hh
    · intro d hd he
      have hh := (threshold_iff T (by decide : 0 < 16384) (Nat.succ_pos d)).mp
        (hM ⟨d,by omega⟩ hd)
      simpa only [MajOK,Nat.cast_pow,Nat.cast_ofNat] using hh
  · rintro ⟨h,hL,hM⟩
    refine ⟨h,?_,?_⟩
    · intro d
      apply (threshold_iff T (by decide) (by decide)).mpr
      simpa only [LitOK,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_one] using hL d.val (Nat.le_of_lt_succ d.isLt)
    · intro d hd
      apply (threshold_iff T (by decide) (Nat.succ_pos _)).mpr
      simpa only [MajOK,Nat.cast_pow,Nat.cast_ofNat] using hM d.val hd (Nat.le_of_lt_succ d.isLt)

def fibreSearch (n : ℕ) : Option (Input n → Bool) :=
  (words (words (List.finRange n))).find? fun T => decide (FibreChecked T)

theorem fibre_search_spec (n : ℕ)
    (h : ∃ T : Input n → Bool, Checked T ∧ (∀ d ≤ n.log2, LitOK d (n.log2/8) T) ∧
      (∀ d, n.log2 ≤ d → d ≤ n → MajOK d T)) :
    ∃ T, fibreSearch n = some T ∧ Checked T ∧ (∀ d ≤ n.log2, LitOK d (n.log2/8) T) ∧
      (∀ d, n.log2 ≤ d → d ≤ n → MajOK d T) := by
  have hh : (fibreSearch n).isSome := by
    obtain ⟨T,hT⟩ := h
    exact List.find?_isSome.mpr ⟨T,all_words _ (all_words _ List.mem_finRange) _,
      decide_eq_true ((fibre_checked_iff T).mpr hT)⟩
  cases he : fibreSearch n with
  | none => simp [he] at hh
  | some T =>
    refine ⟨T,rfl,(fibre_checked_iff T).mp ?_⟩
    unfold fibreSearch at he
    have hh := List.find?_some he
    exact of_decide_eq_true hh
end TensorLimits.BooleanPrediction
