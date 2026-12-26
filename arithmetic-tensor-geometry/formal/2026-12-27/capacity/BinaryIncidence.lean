import GoodResidues
import WitnessMass
import TwelveCorollary

/-!
# Binary incidence lemma at the manuscript parameters

Ali Reza Motavalli, Independent researcher
For Zohre

The dependent-pair count, its exponential estimate and a single list
with many independent fibres of controlled size hold for m at least 1024.
Formal development assisted by Astra (OpenAI Codex).
-/
namespace Twelve.Concrete

theorem binary_incidence {m : ℕ} (hm : 1024 ≤ m) :
    let v := m/2
    let r : ℕ := 2^Nat.log 2 (m/32)
    let A : ℕ := 2^(v - Nat.log 2 (m/32))
    let δ := circuitBound v r A
    (∑ p : Coeff v (ZMod A) × ZMod A, ind (bad p.1 p.2)) ≤
      (Fintype.card (Coeff v (ZMod A)) : ℝ) * A * δ ∧
    δ ≤ Real.exp (-(v:ℝ)/8) ∧
    ∃ h : Coeff v (ZMod A), (A:ℝ)/2 ≤ (goodResidues h r).card := by
  let v := m/2
  let r : ℕ := 2^Nat.log 2 (m/32)
  let A : ℕ := 2^(v - Nat.log 2 (m/32))
  obtain ⟨hr,_,ha⟩ := parameters hm
  have h₁ : 512 ≤ v := by unfold v; omega
  have h₂ : (32:ℝ) ≤ r := by exact_mod_cast hr
  have h₃ : (r:ℝ) ≤ (2*v + 1)/32 := by
    have h : r ≤ m/32 := Nat.pow_log_le_self 2 (by omega)
    have h' : r * 32 ≤ 2*v+1 := by unfold v; omega
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 32)).mpr
    exact_mod_cast h'
  have h₄ : (2:ℝ)^v = Fintype.card (ZMod A) * (r:ℝ) := by
    rw [ZMod.card,← Nat.cast_mul,show A*r = 2^v from ha,Nat.cast_pow,Nat.cast_ofNat]
  have hlocal : LocalCounts v (ZMod A) := dyadic_counts v _
  have hcount := hlocal.dependent_count (by linarith : (0:ℝ) ≤ r) h₄
  have hdelta := circuit_envelope h₁ h₂ h₃ (by positivity) h₄
  have hcard : (Fintype.card (Word v) : ℝ) = Fintype.card (ZMod A) * (r:ℝ) := by
    simpa [Word] using h₄
  have hgood := many_good_residues h₁ h₂ h₃ hcard hcount
  unfold pairCount at hcount
  rw [ZMod.card] at hcount hdelta hgood
  exact ⟨hcount,hdelta,hgood⟩

#print axioms binary_incidence
end Twelve.Concrete
