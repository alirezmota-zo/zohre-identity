import Binary.Model

/-! # Product formula, diagonal specialisation and the exact endpoint -/

namespace Discovery.Binary

/-- The rational representative of a binary digit. -/
def bit (a : ZMod 2) : ℚ := if a = 1 then 1 else 0

/-- Products of the zero-one lifts implement simultaneous membership. -/
theorem target_product {N d : ℕ} (A : Table N) (x : Fin d → Fin N) (y : Fin N) :
    target A x y = ∏ i, bit (A (x i) y) := by
  simp only [target, bit, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left,
    Finset.prod_const_one]

theorem identity_target {N d : ℕ} (x : Fin d → Fin N) (y : Fin N) :
    target (1 : Table N) x y = if ∀ i, x i = y then 1 else 0 := by
  simp [target, Matrix.one_apply]

/-- The identity case agrees with the earlier definition, including the
normalisation of the squared Frobenius error. -/
theorem identity_iff (n d M b q : ℕ) :
    Wireless (1 : Table (2^n)) n d M b q ↔ Alphabet.Wireless n d M b q := by
  simp only [Wireless, identity_target, Alphabet.Wireless, Nat.cast_pow, Nat.cast_ofNat]

/-- Allocate one product per column, choosing zero for unused summands. -/
theorem exact_wireless {N n d M q : ℕ} (A : Table N) (hm : N ≤ M) :
    Wireless A n d M 0 q := by
  let f : Fin N → Fin M := Fin.castLE hm
  have hf : Function.Injective f := Fin.castLE_injective hm
  let u := fun (t : Fin M) (i : Fin N) =>
    Function.extend f (fun y => bit (A i y)) (fun _ => (0:ℚ)) t
  let v := fun (t : Fin M) (y : Fin N) => if f y = t then (1:ℚ) else 0
  refine ⟨u, v, fun _ _ => 0, fun _ _ => 0, ?_, ?_⟩
  · intro x y
    have hz : (∑ t, (∏ i, u t (x i)) * v t y) = target A x y := by
      unfold v
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_ite_eq, target_product]
      simp only [u, hf.extend_apply]
    dsimp only
    rw [hz]
    refine ⟨by simp, ?_, ⟨0, by simp⟩, by simp⟩
    exact ⟨if ∀ i, A (x i) y = 1 then 1 else 0, by simp [target]⟩
  · simp

end Discovery.Binary
