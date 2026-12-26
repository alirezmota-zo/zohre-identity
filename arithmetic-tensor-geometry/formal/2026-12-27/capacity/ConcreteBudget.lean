import ConcreteAddress

/-! Range, writing capacity, and the product budget. -/
namespace Twelve.Concrete
open Finset
variable {Q j u v r A : ℕ}

theorem range_identity (Q u : ℕ) (hr : A*r = 2^(v+1)) :
    span₁ Q u v A * r = 8 * (2*Q)^(u+v) := by
  unfold span₁ span₂
  calc
    _ = 4 * (A*r) * 2^u * Q^(u+v) := by ring
    _ = _ := by rw [hr,pow_succ,mul_pow,pow_add]; ring

theorem range_bound (Q : ℕ) (hr : A*r = 2^(v+1))
    (hk : j+(u+v+1) ≤ 128*r) :
    (j+(u+v+1)) * (2*(2*Q)^j * span₁ Q u v A) ≤ 2048 * (2*Q)^(j+(u+v)) := by
  apply (Nat.mul_le_mul_right (2*(2*Q)^j * span₁ Q u v A) hk).trans
  calc
    _ = 256 * (2*Q)^j * (span₁ Q u v A * r) := by ring
    _ ≤ _ := by rw [range_identity Q u hr, pow_add _ j]; exact le_of_eq (by ring)

theorem double_le_pow (j : ℕ) : 2*j ≤ 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    by_cases hz : j = 0
    · subst j; norm_num
    · omega

theorem writers_fit (hQ : 1 ≤ Q) (hk : j+(u+v+1) ≤ 2*j+1)
    {w : ℤ} {K : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) :
    ((writers j u v).card : ℤ) ≤ ((2:ℤ)^bits w K)^((2*Q)^j) := by
  have h₁ : (writers j u v).card ≤ j+(u+v+1) := by
    simpa using (card_le_univ (writers j u v))
  have h₂ : 2*j ≤ (2*Q)^j :=
    (double_le_pow j).trans (Nat.pow_le_pow_left (by omega) _)
  have h₃ : (2*Q)^j < 2^((2*Q)^j) := Nat.lt_two_pow_self
  have h₄ : (2:ℝ) ≤ 2 ^ bits w K := by
    have hw' : (2:ℝ) ≤ w := by exact_mod_cast hw
    apply le_trans _ (bits_spec hw hK).1
    nlinarith
  have h₅ : 2 ≤ (2:ℕ) ^ bits w K := by exact_mod_cast h₄
  have h₆ := Nat.pow_le_pow_left h₅ ((2*Q)^j)
  have h₇ : (writers j u v).card ≤ ((2:ℕ)^bits w K)^((2*Q)^j) := by omega
  exact_mod_cast h₇

def Mass (A t : ℕ) [NeZero A] : Prop :=
  (∑ p : Coeff t (ZMod A) × ZMod A, ind (bad p.1 p.2)) ≤
    (Fintype.card (Coeff t (ZMod A)):ℝ) * Fintype.card (ZMod A) * Real.exp (-(t:ℝ)/8)

/-- Every bit pattern, indeed every integer target, has a twelve-product
realization on the entire (2Q)-ary grid under the circuit mass estimate. -/
theorem concrete_budget [NeZero A] (hQ : 1 ≤ Q)
    (hL : j+(u+v+1) ≤ 2*j+1) (hk : j+(u+v+1) ≤ 128*r)
    (hv : v+1 ≤ 2^u) (hv' : 512 ≤ v+1) (hr : 32 ≤ r) (hA : A*r = 2^(v+1))
    (mass : Mass A (v+1))
    {w : ℤ} {K : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) :
    ∃ b : ℕ, (b:ℝ) ≤ 12288 * scale w K * ((2*Q)^(j+(u+v)):ℕ) / ((j+(u+v+1):ℕ):ℝ) ∧
      ∀ T : Grid Q j u v → ℤ, Reads (fun x s => x s) w K b T := by
  have card : (Fintype.card (Word (v+1)):ℝ) = Fintype.card (ZMod A) * (r:ℝ) := by
    rw [ZMod.card, ← Nat.cast_mul, hA]
    simp [Word]
  obtain ⟨_,_,out⟩ := block_budget hw hK (show 0 < j+(u+v+1) by omega)
    (range_bound Q hA hk) hv' (show (32:ℝ) ≤ r by exact_mod_cast hr)
    card mass (writers_fit hQ hL hw hK) (decode Q j u v) (blocks Q j hv)
  exact out

#print axioms range_identity
#print axioms range_bound
#print axioms double_le_pow
#print axioms writers_fit
#print axioms concrete_budget
end Twelve.Concrete
