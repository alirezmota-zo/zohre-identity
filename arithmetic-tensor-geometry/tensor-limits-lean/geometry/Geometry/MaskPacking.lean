import Geometry.MaskBinary
import Geometry.MaskCode
import Geometry.MaskSum
import Geometry.MaskTernary

/-! Bounds on masked words in the modular part of Theorem 7.1.
The test space may be chosen separately at each prime. -/
noncomputable section
namespace TensorLimits.MaskPacking

variable {r s w Q m h a : ℕ} {X J : Type} [Fintype X]

theorem closed_sum [Fintype J] (A : ℕ → Matrix (Fin r) (Fin s) ℚ)
    (I : Finset (Fin r)) (v : J → ↥I → ℤ)
    (hv : ∀ j, MaskCRT.member m A I (v j)) (c : J → ℤ) :
    MaskCRT.member m A I (fun i => ∑ j, c j * v j i) := by
  intro p hp
  exact MaskSum.weighted (Nat.prime_of_mem_primeFactors hp) (A p) I v
    (fun j => hv j p hp) c

theorem ternary_count (hQ : 0 < Q) (hw : 3^h ≤ w)
    (A : ℕ → Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r))
    (b v g e : X → ↥I → ℤ)
    (hb : ∀ x i, b x i = 0 ∨ b x i = 1) (hi : Function.Injective b)
    (he : ∀ x i, 256*|e x i| ≤ (Q:ℤ))
    (hv : ∀ x i, v x i = (Q:ℤ)*(b x i + w*g x i) + e x i)
    (hm : ∀ x, MaskCRT.member (Q*w) A I (v x)) :
    Fintype.card X ^ h ≤ (Q*w)^s := by
  have hp : 0 < Q*w := Nat.mul_pos hQ ((Nat.pow_pos (by decide : 0 < 3)).trans_le hw)
  let u (x : Fin h → X) (i : ↥I) := ∑ j : Fin h, (3:ℤ)^j.val * v (x j) i
  have hc (x : Fin h → X) : MaskCRT.member (Q*w) A I (u x) :=
    closed_sum A I (fun j => v (x j)) (fun j => hm (x j)) (fun j => (3:ℤ)^j.val)
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    MaskCRT.count hp A I u hc (MaskTernary.inject hQ hw b v g e hb hi he hv)

theorem binary_count (hQ : 0 < Q) (hw : 2^h ≤ w) (hw' : 2 ≤ w)
    (A : ℕ → Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r))
    (b v g e : X → ↥I → ℤ)
    (hb : ∀ x i, b x i = 0 ∨ b x i = 1) (hi : Function.Injective b)
    (he : ∀ x i, 4*((w^(a-1)*2^h:ℕ):ℤ)*|e x i| ≤ (Q:ℤ))
    (hv : ∀ x i, v x i = (Q:ℤ)*(b x i + w*g x i) + e x i)
    (hm : ∀ x, MaskCRT.member (Q*w^a) A I (v x)) :
    Fintype.card X ^ (h*a) ≤ (Q*w^a)^s := by
  have hp : 0 < Q*w^a := Nat.mul_pos hQ (Nat.pow_pos (by omega))
  let f (y : Fin h → X) (i : ↥I) := ∑ j : Fin h, (2:ℤ)^j.val * v (y j) i
  have hf (y : Fin h → X) : MaskCRT.member (Q*w^a) A I (f y) :=
    closed_sum A I (fun j => v (y j)) (fun j => hm (y j)) (fun j => (2:ℤ)^j.val)
  let u (x : Fin a → Fin h → X) (i : ↥I) := ∑ t : Fin a, (w:ℤ)^t.val * f (x t) i
  have hc (x : Fin a → Fin h → X) : MaskCRT.member (Q*w^a) A I (u x) :=
    closed_sum A I (fun t => f (x t)) (fun t => hf (x t)) (fun t => (w:ℤ)^t.val)
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.pow_mul] using
    MaskCRT.count hp A I u hc (MaskBinary.inject hQ hw hw' b v g e hb hi he hv)
end TensorLimits.MaskPacking
