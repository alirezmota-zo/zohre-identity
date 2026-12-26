import TwelveCorollary
import CircuitCount

/-! Connecting the two local frequency estimates to the concrete input
used by the twelve-product theorem. -/
namespace Twelve.Concrete

theorem of_local {m : ℕ} (hm : 1024 ≤ m)
    (hc : LocalCounts (m/2) (ZMod (2^(m/2 - Nat.log 2 (m/32))))) : CircuitInput m := by
  obtain ⟨hr,_,hA⟩ := parameters hm
  apply hc.mass (r:=((2 ^ Nat.log 2 (m/32):ℕ):ℝ)) (by omega)
    (by exact_mod_cast hr)
  · have hl := Nat.pow_log_le_self 2 (show m/32 ≠ 0 by omega)
    have h : 2^Nat.log 2 (m/32) * 32 ≤ 2*(m/2)+1 := by omega
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 32)).mpr
    exact_mod_cast h
  · rw [ZMod.card, ← Nat.cast_mul, hA, Nat.cast_pow, Nat.cast_ofNat]

#print axioms of_local
end Twelve.Concrete
