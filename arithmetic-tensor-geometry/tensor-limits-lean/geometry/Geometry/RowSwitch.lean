import Geometry.WalshDecodeCost

/-! Selection with two products per internal node. Only the affine
coefficients change with the row. All powers are computed once. -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset Interpolation Isolation
variable {m n k a q B : ℕ}

def tail : Bits (m+1) → Bits m
  | .cons _ x => x

def prefixBits (m : ℕ) : (d : ℕ) → Bits (m+d) → Bits d
  | 0, _ => .nil
  | d+1, .cons u x => .cons u (prefixBits m d x)

def suffixBits (m : ℕ) : (d : ℕ) → Bits (m+d) → Bits m
  | 0, x => x
  | d+1, .cons _ x => suffixBits m d x

def attach (m : ℕ) : (d : ℕ) → Bits d → Bits m → Bits (m+d)
  | 0, .nil, x => x
  | d+1, .cons u y, x => .cons u (attach m d y x)

theorem rejoin (d : ℕ) (x : Bits (m+d)) :
    attach m d (prefixBits m d x) (suffixBits m d x) = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases x with
    | cons u x => simp [attach,prefixBits,suffixBits,ih]

lemma Cost.lift_one {f : Bits m → ℤ} (h : Cost f k) :
    Cost (fun x => f (tail x)) k := by
  induction h with
  | constant c => exact Cost.constant _
  | bit i =>
    have he : (fun x : Bits (m+1) => if mask (tail x) i then (1:ℤ) else 0) =
        (fun x => if mask x i.succ then 1 else 0) := by
      funext x
      cases x
      simp [tail,mask]
    rw [he]
    exact Cost.bit _
  | scalar t _ ih => exact ih.scalar t
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | square _ i => exact i.square

lemma Cost.lift {f : Bits m → ℤ} (h : Cost f k) (d : ℕ) :
    Cost (fun x => f (suffixBits m d x)) k := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have he : suffixBits m (d+1) = fun x => suffixBits m d (tail x) := by
      funext x;cases x;rfl
    rw [he]
    exact ih.lift_one

def switches (d : ℕ) := 2*(2^d-1)

theorem switch_cost (d : ℕ) (f : Bits d → Bits m → ℤ)
    (h : ∀ i, Cost (f i) 0) :
    Cost (fun x => f (prefixBits m d x) (suffixBits m d x)) (switches d) := by
  induction d with
  | zero => exact h .nil
  | succ d ih =>
    have L := (ih (fun y => f (.cons false y)) (fun _ => h _)).lift_one
    have R := (ih (fun y => f (.cons true y)) (fun _ => h _)).lift_one
    have U := Cost.bit (0 : Fin (m+d+1))
    have H := (((Cost.constant 1).add (U.scalar (-1))).mul L).add (U.mul R)
    have he : switches (d+1) = 0+switches d+1+(0+switches d+1) := by
      unfold switches
      rw [pow_succ]
      have : 0 < (2:ℕ)^d := by positivity
      omega
    rw [he]
    refine (show _ = (fun x => f (prefixBits m (d+1) x) (suffixBits m (d+1) x)) from ?_) ▸ H
    funext x
    cases x with
    | cons b x => cases b <;> simp [tail,mask,prefixBits,suffixBits]

def rowGates (q d : ℕ) := q+8 + 256*(q+9)*(q.log2+1+switches d+1) + 1

theorem row_cost (d g : ℕ) (u : Fin q → ℤ) (ws : List (Draw q (2^B)))
    (hl : ws.length = 256*(q+9)) (c : Bits d → Col a ws.length → ℤ) :
    Cost (fun x => expression g (ordinaryPower q) (tagPower q) u ws
      (c (prefixBits (a+q) d x)) (suffixBits (a+q) d x)) (rowGates q d) := by
  simp_rw [factored]
  unfold rowGates
  rw [← hl]
  refine Cost.mul (((plain_free _).pow (q+8)).lift d) (Cost.sum _ ?_)
  intro j
  exact (((channel_free _ _ _).pow (q.log2+1)).lift d).mul
    (switch_cost d (fun i => linear g (fun t => c i (j,t))) (fun _ => linear_free _ _))
end TensorLimits.WalshDecode
