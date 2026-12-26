import ConcreteBudget

/-! The twelve-product corollary for the manuscript's exact dimensions and
modulus, conditional in large dimensions only on the circuit count. -/
namespace Twelve.Concrete

/-- Count of dependent coefficient/residue pairs required from the circuit lemma
at a single suffix dimension m. The group has order 2^(m/2) divided by the
largest power of two at most m/32, using integer quotients. -/
def CircuitInput (m : ℕ) : Prop :=
  Mass (2^(m/2 - Nat.log 2 (m/32))) (m/2)

theorem parameters {m : ℕ} (hm : 1024 ≤ m) :
    32 ≤ 2 ^ Nat.log 2 (m/32) ∧
    m < 64 * 2 ^ Nat.log 2 (m/32) ∧
    2^(m/2 - Nat.log 2 (m/32)) * 2 ^ Nat.log 2 (m/32) = 2^(m/2) := by
  have hi : 5 ≤ Nat.log 2 (m/32) :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hu := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (m/32)
  rw [pow_succ] at hu
  have hl := Nat.pow_log_le_self 2 (show m/32 ≠ 0 by omega)
  have ht : Nat.log 2 (m/32) < 2 ^ Nat.log 2 (m/32) := Nat.lt_two_pow_self
  exact ⟨Nat.pow_le_pow_right (show 0 < 2 by decide) hi, by omega, Nat.pow_sub_mul_pow 2 (by omega)⟩

theorem large_case {k Q : ℕ} (hk : 2048 ≤ k) (hQ : 1 ≤ Q)
    (mass : CircuitInput (k - k/2))
    {w : ℤ} {K : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) :
    ∃ b : ℕ, (b:ℝ) ≤ 12288 * scale w K * ((2*Q)^(k-1):ℕ) / (k:ℝ) ∧
      ∀ T : (Fin k → Fin (2*Q)) → ℤ, Reads (fun x s => x s) w K b T := by
  let m := k-k/2
  let j := k/2
  let u := m-m/2
  let v := m/2-1
  have hm : 1024 ≤ m := by unfold m; omega
  have hv : m/2 = v+1 := by unfold v; omega
  have hu : v+1 ≤ u := by unfold u; omega
  have hj : k = j+(u+v+1) := by unfold j u; unfold m at *; omega
  have hL : j+(u+v+1) ≤ 2*j+1 := by unfold j at *; omega
  obtain ⟨hr,hr',hA⟩ := parameters hm
  have hP : j+(u+v+1) ≤ 128 * 2^Nat.log 2 (m/32) := by
    have hk' : k ≤ 2*m := by unfold m; omega
    omega
  have e : k-1 = j+(u+v) := by omega
  change Mass (2^(m/2 - Nat.log 2 (m/32))) (m/2) at mass
  rw [hv] at hA mass
  rw [e,hj]
  exact concrete_budget hQ hL hP (hu.trans Nat.lt_two_pow_self.le)
    (by omega) hr hA mass hw hK

theorem twelve_products {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (circuit : 2048 < k → CircuitInput (k - k/2))
    {w : ℤ} {K : ℝ} (hw : 2 ≤ w) (hK : 256 ≤ K) :
    ∃ b : ℕ, (b:ℝ) ≤ 12288 * scale w K * (((2^n)^k / 2^n):ℕ) / (k:ℝ) ∧
      ∀ T : (Fin k → Fin (2^n)) → ℤ, Reads (fun x s => x s) w K b T := by
  have hn' : 0 < (2:ℕ)^n := by positivity
  have e : (2^n)^k / 2^n = (2^n)^(k-1) := by
    apply Nat.div_eq_of_eq_mul_right hn'
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [e]
  by_cases hs : k ≤ 2048
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact small_k (2^n) j hs hw hK
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [pow_succ']
    exact large_case (Q:=2^d) (k:=k) (by omega) (Nat.pow_pos (by decide)) (circuit (by omega)) hw hK

#print axioms parameters
#print axioms large_case
#print axioms twelve_products
end Twelve.Concrete
