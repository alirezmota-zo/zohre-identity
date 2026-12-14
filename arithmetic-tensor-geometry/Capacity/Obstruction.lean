import Capacity.Witness
import Capacity.Grid
import Capacity.Large
import Capacity.Tail

/-!
# Both arithmetic obstructions

The first proof clears the denominator of a small residual. The second
clears it on the other side of the equality and uses divisibility by a
large modulus. Only the aggregate tensor is required to be on a grid.
-/
namespace Capacity
open Finset MvPolynomial
noncomputable section
variable {m d p a r M b s q w L : ℕ} {K : ℝ}

/-- The underlying bit as a real number. -/
def bit (z : Fin m → Bool) (i : Fin m) : ℝ := if z i then 1 else 0

/-- A witness against every integral shift modulo w. -/
def UnitAt (c : Finset (Fin m) → ℤ) (z : Fin m → Bool) (w : ℕ) : Prop :=
  ∀ G : Fin m → ℤ, 1 ≤ |jet (fun A => (c A : ℝ)) ∅
    (fun i => bit z i + (w:ℝ) * (G i : ℝ))|

/-- The simultaneous even-shift witness. -/
def OddAt (c : Finset (Fin m) → ℤ) (z : Fin m → Bool) : Prop :=
  ∀ G : Fin m → ℤ, 1 ≤ |jet (fun A => (c A : ℝ)) ∅
    (fun i => bit z i + 2 * (G i : ℝ))|

private theorem gap_zero {x : ℝ} {u : ℕ} {V : ℝ} (hp : 0 < V) (h : ∃ n : ℤ,
    (2:ℝ)^u * x = V * n) (hb : |(2:ℝ)^u * x| < V) : x = 0 := by
  obtain ⟨n,hn⟩ := h
  rw [hn, abs_mul, abs_of_pos hp] at hb
  have hz : n = 0 := by
    by_contra hc
    have hl : (1:ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    exact (not_le.mpr hb) (le_mul_of_one_le_right hp.le hl)
  rw [hz, Int.cast_zero, mul_zero] at hn
  exact (mul_eq_zero.mp hn).resolve_left (by positivity)

/-- The Liouville bound needs only an integral shift and a nonvanishing witness. -/
theorem precision_obstruction (c : Finset (Fin m) → ℤ) (z : Fin m → Bool)
    (hm : m = 4*d) (hc : ∀ A, A.card ≠ d → c A=0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (ho : UnitAt c z w)
    (Z : Fin m → ℝ) (hz : ∀ i, ∃ n : ℤ, (2:ℝ)^b * Z i = n)
    (hd : ∀ I : Finset (Fin m), I.card + s < d → jet (fun A => (c A : ℝ)) I Z = 0)
    (g : Fin m → ℤ) (hK : 2^8 ≤ K)
    (he : ∀ i, |bit z i - (Z i + (w:ℝ) * (g i : ℝ))| ≤ K⁻¹)
    (hb : 16*(1+(b:ℝ)/(2*(Real.log K / Real.log 2)))*s < m) : False := by
  let y : Fin m → ℤ := fun i => (if z i then 1 else 0) - (w:ℤ)*g i
  let e : Fin m → ℝ := -Z + fun i => ((1:ℕ):ℝ) * (y i : ℝ)
  have hye (i : Fin m) : e i = bit z i - (Z i + (w:ℝ)*(g i : ℝ)) := by
    simp [e, y, bit]; ring
  have hge (i : Fin m) : |e i| ≤ K⁻¹ := (hye i).symm ▸ he i
  have hnz (i : Fin m) : ∃ n : ℤ, (2:ℝ)^b * (-Z) i = n := by
    obtain ⟨n,h⟩ := hz i
    exact ⟨-n, by simp [h]⟩
  have hdn (J : Finset (Fin m)) (hj : J.card+s < d) :
      jet (fun A => (c A : ℝ)) J (-Z) = 0 := by rw [jet_neg c hc, hd J hj, mul_zero]
  have hkill := jet_kill (fun A => (c A : ℝ)) Z e
    (fun A ha => by simp [hc A ha]) hd (by
      intro I hi
      apply gap_zero (by positivity) (jet_grid c hc (-Z) hnz hdn y 1 I)
      simpa only [e, Nat.cast_one, one_pow] using jet_small c I e K hm hc hn hi hge hK hb)
  have hsum : (fun i => bit z i + (w:ℝ) * ((-g) i : ℝ)) = Z + e := by
    funext i
    rw [Pi.add_apply, hye]
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  have ho' := ho (-g)
  rw [hsum, hkill, abs_zero] at ho'
  exact (not_le.mpr zero_lt_one) ho'

/-- Reverse the integrality argument. Taylor terms of low order are
divisible by a large power of the modulus. The remaining terms have small sum. -/
theorem modulus_obstruction (c : Finset (Fin m) → ℤ) (z : Fin m → Bool)
    (hm : m = 4*d) (hc : ∀ A, A.card ≠ d → c A=0)
    (hn : ∀ A, (c A).natAbs ≤ 1) (ho : OddAt c z)
    (Z : Fin m → ℝ) (hz : ∀ i, ∃ n : ℤ, (2:ℝ)^b * Z i = n)
    (hd : ∀ I : Finset (Fin m), I.card + s < d → jet (fun A => (c A : ℝ)) I Z = 0)
    (g : Fin m → ℤ) (hK : 2^8 ≤ K)
    (hw : 2^q ≤ w) (he : ∀ i, |bit z i - (Z i + (w:ℝ) * (g i : ℝ))| ≤ K⁻¹)
    (hq : 64 ≤ q) (hb : 32*(1+(b:ℝ)/q)*s < m) : False := by
  let x : Fin m → ℝ := Z + fun i => (w:ℝ) * (g i : ℝ)
  let e : Fin m → ℝ := bit z - x
  have herr (i : Fin m) : |e i| ≤ ((2:ℝ)^8)⁻¹ :=
    (he i).trans (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hK)
  have hx (i : Fin m) : |x i| ≤ 2 := by
    have hh := herr i
    norm_num [e, abs_le] at hh
    have hy : bit z i = 0 ∨ bit z i = 1 := by unfold bit; split <;> simp
    rcases hy with hy | hy <;> rw [abs_le] <;> constructor <;> linarith
  have hzero (I : Finset (Fin m)) (hi : 16*I.card ≤ 3*m) :
      jet (fun A => (c A : ℝ)) I x = 0 := by
    have hw' : (2:ℝ)^q ≤ w := by exact_mod_cast hw
    have hwpos : 0 < (w:ℝ) := lt_of_lt_of_le (by positivity) hw'
    apply gap_zero (by positivity) (jet_grid c hc Z hz hd g w I)
    have h1 := reverse_small c I x hm hc hn hi hx hq hb
    rw [pow_mul (2:ℝ) q (d-I.card-s)] at h1
    exact h1.trans_le (pow_le_pow_left₀ (by positivity) hw' _)
  have ht := reverse_tail c x e hm hc hn hx herr hzero
  have heq : x + e = bit z := add_sub_cancel _ _
  rw [heq] at ht
  have hh : 1 ≤ |jet (fun A => (c A : ℝ)) ∅ (bit z)| := by simpa using ho 0
  exact (not_le.mpr ht) hh

end
end Capacity
