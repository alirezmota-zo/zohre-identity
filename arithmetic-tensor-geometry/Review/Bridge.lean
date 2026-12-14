import Review.Packing
import Discovery.Breakpoint

/-!
# From a coefficient encoding to the wireless model

The caller supplies the rational local factors and their expansion for
every input. The zero exponent coefficient need only be congruent to
the diagonal. Entrywise packing gives both errors, after which the
squared relative norm estimate follows by counting the inputs.
-/

namespace Discovery.Review
open Alphabet ArithmeticBlock

/-- Sufficient conditions for a packed coefficient expansion to give a
wireless approximation. No choice of encoding is asserted here. -/
theorem packed_wireless {ι : Type*} [Fintype ι] {n d M H D q : ℕ}
    (u v : Fin M → Fin (2^n) → ℚ)
    (w : (Fin d → Fin (2^n)) → Fin (2^n) → ι → ℕ)
    (e : (Fin d → Fin (2^n)) → Fin (2^n) → ι → ℤ)
    (hh : q + (d+1)*n ≤ H)
    (hexp : ∀ x y, (∑ t, (∏ i, u t (x i)) * v t y) =
      ∑ i, (w x y i : ℚ) * (2:ℚ)^((H:ℤ) * e x y i))
    (he : ∀ x y i, -(D:ℤ) ≤ e x y i)
    (hw : ∀ x y, ∑ i, w x y i ≤ 2^(H-(q+(d+1)*n)))
    (hc : ∀ x y, ∃ g : ℤ, (∑ i, if e x y i = 0 then (w x y i:ℤ) else 0) =
      (if ∀ i, x i = y then 1 else 0) + 2^q*g) :
    Wireless n d M (H*D) q := by
  have entry : ∀ (x : Fin d → Fin (2^n)) (y : Fin (2^n)), ∃ G E : ℚ,
      let Z := ∑ t, (∏ i, u t (x i)) * v t y
      (if ∀ i, x i = y then (1 : ℚ) else 0) = Z + G + E ∧
      OnGrid (H*D) Z ∧ Divisible q G ∧ |E| ≤ ((2:ℚ)^(q+(d+1)*n))⁻¹ := by
    intro x y
    obtain ⟨g,hg⟩ := hc x y
    have hp := pack (w x y) (e x y) (if ∀ i, x i = y then 1 else 0) g
      (he x y) (by omega : q ≤ H) hh (hw x y) hg
    simpa only [hexp x y, Int.cast_ite, Int.cast_one, Int.cast_zero] using hp
  choose G E hp using entry
  refine ⟨u, v, G, E, hp, ?_⟩
  have hs := relative_error_sq (n := n) E (fun x y => (hp x y).2.2.2)
    (by simp) (by omega)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hs

end Discovery.Review
