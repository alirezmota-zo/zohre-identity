import Geometry.ControlledCost

/-! Finite sizes in the prefix search. The count measures scalar
terms in the decompositions and base copies in all target products.
It is not a bit-complexity bound on rational arithmetic or on decoding. -/
namespace TensorLimits.Controlled
open TensorLimits.Blocks Finset

theorem first_field {γ : ℕ → Type} [∀ i, Encodable (γ i)]
    {k : ℕ} {p : Sigma γ} (h : Encodable.decode k = some p) :
    p.1 = k.unpair.1 ∧ Encodable.decode k.unpair.2 = some p.2 := by
  rw [Encodable.decode_sigma_val,Encodable.decode_nat,Option.bind_some] at h
  cases e : Encodable.decode (α:=γ k.unpair.1) k.unpair.2 with
  | none => simp [e] at h
  | some t =>
    rw [e,Option.map_some,Option.some.injEq] at h
    subst p
    exact ⟨rfl,e⟩

theorem side_bound (i : ℕ) : (listBase i).d ≤ i+2 := by
  unfold listBase
  split
  · simp [Persistence.unitBase]
  · rename_i p h
    unfold entry
    split
    · exact (first_field h).1.le.trans ((Nat.unpair_left_le _).trans (by omega))
    · simp [Persistence.unitBase]

theorem decoded_sizes {B : Base} {p : WitnessCode B} {n k : ℕ} (hk : k ≤ n)
    (hf : headerFits B n k = true) (hd : Encodable.decode k = some p) :
    p.1 ≤ n ∧ p.2.1 ≤ n ∧ B.d^p.1 ≤ n := by
  obtain ⟨hl,ht⟩ := first_field hd
  obtain ⟨hr,_⟩ := first_field ht
  refine ⟨hl.le.trans ((Nat.unpair_left_le _).trans hk),
    hr.le.trans ((Nat.unpair_left_le _).trans ((Nat.unpair_right_le _).trans hk)),?_⟩
  rw [hl]
  exact of_decide_eq_true hf

/-- Full coordinate sweep for one encoded certificate. The first
summand counts base factors, the second counts rank-one terms. -/
def terms (B : Base) (n k : ℕ) :=
  if headerFits B n k then
    match Encodable.decode (α:=WitnessCode B) k with
    | none => 0
    | some p => (B.d^p.1)^3 * (p.1 + p.2.1)
  else 0

theorem terms_bound (B : Base) {n k : ℕ} (hk : k ≤ n) :
    terms B n k ≤ 2*(n+1)^4 := by
  unfold terms
  split
  · rename_i hf
    split
    · exact Nat.zero_le _
    · rename_i p hp
      obtain ⟨hl,hr,hd⟩ := decoded_sizes hk hf hp
      calc
        _ ≤ (n+1)^3 * ((n+1)+(n+1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hd.trans (by omega)) 3) (by omega)
        _ = _ := by ring
  · exact Nat.zero_le _

def sweep (n : ℕ) := ∑ j ∈ range (n+1), ∑ i ∈ range j,
  ∑ k ∈ range (n+1), terms (listBase i) n k

theorem sweep_bound (n : ℕ) : sweep n ≤ 2*(n+1)^7 := by
  unfold sweep
  calc
    _ ≤ ∑ _j ∈ range (n+1), (n+1)*((n+1)*(2*(n+1)^4)) := by
      apply sum_le_sum
      intro j hj
      apply le_trans (b:=∑ _i ∈ range j, (n+1)*(2*(n+1)^4))
      · apply sum_le_sum
        intro i _
        apply le_trans (b:=∑ _k ∈ range (n+1), 2*(n+1)^4)
        · exact sum_le_sum fun k hk => terms_bound _ (Nat.lt_succ_iff.mp (mem_range.mp hk))
        · simp
      · simp only [sum_const,card_range,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (mem_range.mp hj).le
    _ = _ := by simp only [sum_const,card_range,smul_eq_mul]; ring

end TensorLimits.Controlled
