import Zohre.Families

/-!
# Appendix A: a geometric proof of the two-family classification

Each progression of shifts is a right triangle with legs `c - a` and
`a + c - 1` and hypotenuse `2*b - 1`. The weight `a + c - 2*b` is minus the
defect `2*b - a - c`, the excess of the hypotenuse over the second leg.
Cancellation fixes the defect at two or three, and each defect `k` cuts out
the parabola `u^2 = k*(2*v + k)`. The final theorem re-proves
`Zohre.Families.classify` along this route. The two converse directions are
the substitution lemmas `first_relation` and `second_relation`.

Status: this module was written without access to a Lean toolchain and had
not been compiled when it was committed. It is not imported by `Zohre` or
`Audit`, so the verified build is unaffected. Build it with
`lake build +Zohre.Geometry`, then run `lake env lean GeometryAudit.lean`.
-/
namespace Zohre.Geometry

open Zohre.Families

/-- The leg `u = (C - A)/2`, where `A = 2*a - 1` and `C = 2*c - 1`. -/
def legU (a c : ℤ) : ℤ := c - a

/-- The leg `v = (C + A)/2`. -/
def legV (a c : ℤ) : ℤ := a + c - 1

/-- The hypotenuse `B = 2*b - 1`. -/
def hyp (b : ℤ) : ℤ := 2*b - 1

/-- The defect `k = B - v`. -/
def defect (a b c : ℤ) : ℤ := hyp b - legV a c

variable {a b c n : ℤ}

/-! ## Elementary facts about the odd-zeta symbol -/

theorem symbol_ne {s k : ℤ} (h : s ≠ k) : symbol s k = 0 := by
  simp [symbol, h]

theorem symbol_even {s k : ℤ} (h : s % 2 = 0) : symbol s k = 0 := by
  simp [symbol, h]

theorem symbol_self {s : ℤ} (h : s % 2 = 1) : symbol s s = 1 := by
  simp [symbol, h]

theorem symbol_nonneg {s k : ℤ} : 0 ≤ symbol s k := by
  unfold symbol
  split_ifs <;> norm_num

theorem symbol_le_one {s k : ℤ} : symbol s k ≤ 1 := by
  unfold symbol
  split_ifs <;> norm_num

/-! ## Lemma A.1: the triangle of a progression -/

theorem triangle (h : Progression a b c n) :
    0 < legU a c ∧ 0 < legV a c ∧ legU a c ^ 2 + legV a c ^ 2 = hyp b ^ 2 ∧
      square c - square b = 2 * legU a c * legV a c := by
  have he := h.eqn
  have h0 := h.start
  have h2 := h.mid
  have hab := h.ab
  have hbc := h.bc
  unfold square at he
  unfold legU legV hyp square
  exact ⟨by linarith, by linarith, by nlinarith [he], by nlinarith [he]⟩

/-! ## Lemma A.2: the weight is minus the defect -/

theorem weight_eq_neg_defect : a + c - 2*b = -defect a b c := by
  unfold defect hyp legV
  ring

theorem defect_pos (h : Progression a b c n) : 0 < defect a b c := by
  have hw := weight_neg h
  unfold defect hyp legV
  linarith

/-- Equation (A.1): the parabola of the defect. -/
theorem parabola (h : Progression a b c n) :
    legU a c ^ 2 = defect a b c * (2 * legV a c + defect a b c) := by
  have he := h.eqn
  unfold square at he
  unfold legU legV defect hyp
  nlinarith [he]

/-! ## Lemma A.3: cancellation fixes the defect -/

/-- Zero total weight: the defect equals the weight of the prime side. -/
theorem relation_defect {e : ℤ} (r : Relation a b c n e 1) :
    defect a b c = e * pw n := by
  have h1 := r.1
  unfold defect hyp legV
  linarith

/-- Odd zeta exponents for even `n`. -/
theorem zeta_even {e : ℤ} (h : Progression a b c n) (he : n % 2 = 0)
    (r : Relation a b c n e 1) : e = 2 ∧ b = n + 1 := by
  have h1 : (n + 1) % 2 = 1 := by omega
  have hp : po n (n + 1) = 1 := by
    simp only [po, symbol_self h1, symbol_even he, sub_zero]
  have hq := r.2 (n + 1)
  rw [hp, mul_one, one_mul] at hq
  have hpos : 0 < e := by
    have hd := relation_defect r
    have hk := defect_pos h
    rw [pw, if_pos he, mul_one] at hd
    linarith
  have hb : b = n + 1 := by
    by_contra hb
    rw [wo, symbol_ne hb] at hq
    linarith [symbol_nonneg (s := a) (k := n + 1), symbol_nonneg (s := c) (k := n + 1)]
  have ha : a ≠ n + 1 := by
    have := h.ab
    omega
  have hc : c ≠ n + 1 := by
    have := h.bc
    omega
  rw [wo, symbol_ne ha, symbol_ne hc, hb, symbol_self h1] at hq
  exact ⟨by linarith, hb⟩

/-- Odd zeta exponents for odd `n`. -/
theorem zeta_odd {e : ℤ} (h : Progression a b c n) (ho : n % 2 = 1)
    (r : Relation a b c n e 1) : e = 1 ∧ (n = a ∨ n = c) := by
  have h0 : (n + 1) % 2 = 0 := by omega
  have hne : ¬ (n % 2 = 0) := by omega
  have hp : po n n = -1 := by
    simp only [po, symbol_even h0, symbol_self ho, zero_sub]
  have hq := r.2 n
  rw [hp, one_mul, wo] at hq
  have hpos : 0 < e := by
    have hd := relation_defect r
    have hk := defect_pos h
    rw [pw, if_neg hne] at hd
    linarith
  have he1 : 1 ≤ e := by omega
  have hend : n = a ∨ n = c := by
    by_contra hcon
    push_neg at hcon
    rw [symbol_ne (Ne.symm hcon.1), symbol_ne (Ne.symm hcon.2)] at hq
    linarith [symbol_nonneg (s := b) (k := n)]
  refine ⟨?_, hend⟩
  rcases hend with hna | hnc
  · have hc : c ≠ n := by
      have := h.ab
      have := h.bc
      omega
    rw [symbol_ne hc] at hq
    linarith [symbol_le_one (s := a) (k := n), symbol_nonneg (s := b) (k := n)]
  · have ha : a ≠ n := by
      have := h.ab
      have := h.bc
      omega
    rw [symbol_ne ha] at hq
    linarith [symbol_le_one (s := c) (k := n), symbol_nonneg (s := b) (k := n)]

/-- Lemma A.3: every cancellation has defect two or three. -/
theorem cancel_defect {e : ℤ} (h : Progression a b c n) (r : Relation a b c n e 1) :
    (n % 2 = 0 ∧ e = 2 ∧ defect a b c = 2) ∨ (n % 2 = 1 ∧ e = 1 ∧ defect a b c = 3) := by
  have hd := relation_defect r
  by_cases he : n % 2 = 0
  · obtain ⟨he2, -⟩ := zeta_even h he r
    rw [pw, if_pos he, he2] at hd
    exact Or.inl ⟨he, he2, by linarith⟩
  · obtain ⟨he1, -⟩ := zeta_odd h (by omega) r
    rw [pw, if_neg he, he1] at hd
    exact Or.inr ⟨by omega, he1, by linarith⟩

/-- Pythagoras' own family has defect one and never cancels. -/
theorem defect_ne_one {e : ℤ} (h : Progression a b c n) (r : Relation a b c n e 1) :
    defect a b c ≠ 1 := by
  rcases cancel_defect h r with ⟨-, -, hk⟩ | ⟨-, -, hk⟩ <;> omega

/-! ## The two parabolas -/

/-- Defect two gives Plato's family with even parameter. -/
theorem defect_two (h : Progression a b c n) (hk : defect a b c = 2) :
    ∃ r : ℤ, 1 ≤ r ∧ a = 2*r*(r-1) ∧ b = 2*r^2+1 ∧ c = 2*r*(r+1) := by
  have hp := parabola h
  rw [hk] at hp
  unfold legU legV at hp
  unfold defect hyp legV at hk
  have hab := h.ab
  have hbc := h.bc
  obtain ⟨m, hm⟩ : ∃ m, c - a = 2*m := ⟨(c - a)/2, by omega⟩
  rw [hm] at hp
  have hs : a + c = m^2 := by nlinarith [hp]
  have hsq : m^2 = 2*b - 2 := by linarith
  have hme : m % 2 = 0 := by
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h0 | h1
    · exact h0
    · exfalso
      obtain ⟨t, rfl⟩ : ∃ t, m = 2*t + 1 := ⟨m/2, by omega⟩
      have ht : (2*t + 1)^2 = 4*(t^2 + t) + 1 := by ring
      omega
  obtain ⟨r, rfl⟩ : ∃ r, m = 2*r := ⟨m/2, by omega⟩
  exact ⟨r, by omega, by nlinarith, by nlinarith, by nlinarith⟩

/-- Defect three gives three times Pythagoras' family. -/
theorem defect_three (h : Progression a b c n) (hk : defect a b c = 3) :
    ∃ j : ℤ, 1 ≤ j ∧ a = 3*j^2-1 ∧ b = 3*j*(j+1)+2 ∧ c = 3*(j+1)^2-1 := by
  have hp := parabola h
  rw [hk] at hp
  unfold legU legV at hp
  unfold defect hyp legV at hk
  have hab := h.ab
  have hbc := h.bc
  have hst := h.start
  generalize hu : c - a = u at hp
  have hu3 : u % 3 = 0 := by
    rcases (show u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 by omega) with h0 | h1 | h2
    · exact h0
    · exfalso
      obtain ⟨t, rfl⟩ : ∃ t, u = 3*t + 1 := ⟨u/3, by omega⟩
      have ht : (3*t + 1)^2 = 3*(3*t^2 + 2*t) + 1 := by ring
      omega
    · exfalso
      obtain ⟨t, rfl⟩ : ∃ t, u = 3*t + 2 := ⟨u/3, by omega⟩
      have ht : (3*t + 2)^2 = 3*(3*t^2 + 4*t + 1) + 1 := by ring
      omega
  obtain ⟨w, rfl⟩ : ∃ w, u = 3*w := ⟨u/3, by omega⟩
  have h3 : 3*w^2 = 2*(a + c) + 1 := by nlinarith [hp]
  have hwo : w % 2 = 1 := by
    rcases (show w % 2 = 0 ∨ w % 2 = 1 by omega) with h0 | h1
    · exfalso
      obtain ⟨s, rfl⟩ : ∃ s, w = 2*s := ⟨w/2, by omega⟩
      have hs : (2*s)^2 = 4*s^2 := by ring
      omega
    · exact h1
  obtain ⟨j, rfl⟩ : ∃ j, w = 2*j + 1 := ⟨w/2, by omega⟩
  have ha : a = 3*j^2 - 1 := by nlinarith [h3, hu]
  have hj1 : 1 ≤ j := by
    have hj0 : 0 ≤ j := by omega
    rcases (show j = 0 ∨ 1 ≤ j by omega) with h0 | h1
    · rw [h0] at ha
      norm_num at ha
      linarith
    · exact h1
  exact ⟨j, hj1, ha, by nlinarith [h3, hu, hk], by nlinarith [h3, hu]⟩

/-! ## Second proof of Theorem 4.1 -/

theorem classify_geometric (h : Progression a b c n) (e : ℤ) :
    Relation a b c n e 1 ↔ (e = 2 ∧ First a b c n) ∨ (e = 1 ∧ Second a b c n) := by
  constructor
  · intro rel
    have hd := relation_defect rel
    by_cases he : n % 2 = 0
    · obtain ⟨he2, hb⟩ := zeta_even h he rel
      rw [pw, if_pos he, he2] at hd
      obtain ⟨r, hr, ha, hb', hc⟩ := defect_two h (by linarith)
      exact Or.inl ⟨he2, r, hr, ha, hb', hc, by linarith⟩
    · have ho : n % 2 = 1 := by omega
      obtain ⟨he1, hend⟩ := zeta_odd h ho rel
      rw [pw, if_neg he, he1] at hd
      obtain ⟨j, hj, ha, hb, hc⟩ := defect_three h (by linarith)
      exact Or.inr ⟨he1, j, hj, ha, hb, hc, hend, ho⟩
  · rintro (⟨rfl, hf⟩ | ⟨rfl, hs⟩)
    · exact first_relation hf
    · exact second_relation hs

end Zohre.Geometry
