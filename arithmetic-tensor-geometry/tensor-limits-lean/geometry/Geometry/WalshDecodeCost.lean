import Geometry.WalshDecodeReading

/-! # Nonscalar multiplication count for the actual readout numerator

An explicit arithmetic derivation uses the ordinary power once. The square
rule reuses its operand. Sums add the costs of their separate summands. -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset Interpolation Isolation
open scoped Classical
variable {n a q d e g B h : ℕ}

inductive Cost {n : ℕ} : (Bits n → ℤ) → ℕ → Prop where
  | constant (c : ℤ) : Cost (fun _ => c) 0
  | bit (i : Fin n) : Cost (fun x => if mask x i then 1 else 0) 0
  | scalar {f : Bits n → ℤ} {k : ℕ} (t : ℤ) : Cost f k → Cost (fun x => t*f x) k
  | add {f v : Bits n → ℤ} {k l : ℕ} : Cost f k → Cost v l → Cost (fun x => f x+v x) (k+l)
  | mul {f v : Bits n → ℤ} {k l : ℕ} : Cost f k → Cost v l → Cost (fun x => f x*v x) (k+l+1)
  | square {f : Bits n → ℤ} {k : ℕ} : Cost f k → Cost (fun x => (f x)^2) (k+1)

lemma Cost.sum {m k : ℕ} (f : Fin m → Bits n → ℤ) (hf : ∀ j, Cost (f j) k) :
    Cost (fun x => ∑ j, f j x) (m*k) := by
  induction m with
  | zero => simpa using (Cost.constant (n:=n) 0)
  | succ m ih =>
    simp only [Fin.sum_univ_succ,Nat.succ_mul,add_comm (m*k)]
    exact (hf 0).add (ih (fun j => f j.succ) (fun j => hf j.succ))

lemma Cost.pow {f : Bits n → ℤ} (hf : Cost f 0) (r : ℕ) :
    Cost (fun x => (f x)^(2^r)) r := by
  induction r with
  | zero => simpa
  | succ r ih =>
    simp only [Nat.pow_succ,pow_mul]
    exact ih.square

def plain (g : ℕ) (x : Bits (a+q)) := affine g (fun i => 2^i.val) (fun _ => 1) (leftBits x)
def channel (g : ℕ) (u : Fin q → ℤ) (w : Draw q (2^B)) (x : Bits (a+q)) :=
  affine g (fun i => (u i).toNat) (point w) (rightBits x)
def linear (g : ℕ) (c : Fin (a+1) → ℤ) (x : Bits (a+q)) :=
  (∑ i : Fin a, (2:ℤ)^(g*2^i.val)*c i.castSucc*(if leftBits x i then 1 else 0)) + c (Fin.last a)


theorem factored (g d e : ℕ) (u : Fin q → ℤ) (ws : List (Draw q (2^B)))
    (c : Col a ws.length → ℤ) (x : Bits (a+q)) :
    expression g d e u ws c x =
      (plain g x)^d * ∑ j : Fin ws.length, (channel g u (ws.get j) x)^e *
        linear g (fun i => c (j,i)) x := by
  rw [expression,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Fin.sum_univ_castSucc,linear,mul_add,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp only [term,ordinary,plain,channel,Fin.val_castSucc,i.isLt,dif_pos]
    ring
  · simp [term,ordinary,plain,channel]
    ring

lemma plain_free (g : ℕ) : Cost (plain (a:=a) (q:=q) g) 0 := by
  have h := Cost.sum (m:=a) (k:=0) (n:=a+q)
    (fun i x => (2:ℤ)^(g*2^i.val) * 1 * (if leftBits x i then 1 else 0))
    (fun i => Cost.scalar _ (Cost.bit (Fin.castAdd q i)))
  rw [Nat.mul_zero] at h
  exact (Cost.constant 1).add h

lemma channel_free (g : ℕ) (u : Fin q → ℤ) (w : Draw q (2^B)) :
    Cost (channel (a:=a) g u w) 0 := by
  have h := Cost.sum (m:=q) (k:=0) (n:=a+q)
    (fun i x => (2:ℤ)^(g*(u i).toNat) * point w i * (if rightBits x i then 1 else 0))
    (fun i => Cost.scalar _ (Cost.bit (Fin.natAdd a i)))
  rw [Nat.mul_zero] at h
  exact (Cost.constant 1).add h

lemma linear_free (g : ℕ) (c : Fin (a+1) → ℤ) : Cost (linear (q:=q) g c) 0 := by
  have h := Cost.sum (m:=a) (k:=0) (n:=a+q)
    (fun i x => (2:ℤ)^(g*2^i.val) * c i.castSucc * (if leftBits x i then 1 else 0))
    (fun i => Cost.scalar _ (Cost.bit (Fin.castAdd q i)))
  rw [Nat.mul_zero] at h
  exact h.add (Cost.constant _)

theorem expression_cost (g : ℕ) (u : Fin q → ℤ) (ws : List (Draw q (2^B)))
    (c : Col a ws.length → ℤ) :
    Cost (expression g (ordinaryPower q) (tagPower q) u ws c)
      (q+8 + ws.length * (q.log2+2) + 1) := by
  rw [funext (factored g (ordinaryPower q) (tagPower q) u ws c)]
  refine Cost.mul ((plain_free _).pow (q+8)) (Cost.sum _ ?_)
  intro i
  exact ((channel_free _ _ _).pow (q.log2+1)).mul (linear_free _ _)

end TensorLimits.WalshDecode
