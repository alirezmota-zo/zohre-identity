import Geometry.RowSwitch
import Geometry.WalshPrecision

/-! A nonscalar program with a free rational output scaling. Both the
grid condition and the error criterion refer to its actual output. -/
namespace TensorLimits.WalshDecode
open Decode Walsh Finset Interpolation Isolation
noncomputable section
variable {n m q a d D b r : ℕ} {w K : ℤ}

def ReadsAt (T : Bits n → ℤ) (w K : ℤ) (b r : ℕ) :=
  ∃ (F : Bits n → ℤ) (t : ℕ), Cost F r ∧ t ≤ b ∧ ∀ x,
    let Z := (F x:ℚ) / 2^t
    (∃ z : ℤ, (2:ℚ)^b * Z = z) ∧
    ∃ k : ℤ, 0 ≤ (T x : ℚ) - Z - (w:ℚ)*k ∧
      (T x : ℚ) - Z - (w:ℚ)*k ≤ 1/(K:ℚ)

def constantFactor (w K : ℤ) := 400*(7170 + overhead w K)
def firstLog (n : ℕ) := n.log2+9
def nextLog (n : ℕ) := n.log2.log2+5

lemma grid_lift (F : ℤ) (h : m ≤ b) :
    ∃ z : ℤ, (2:ℚ)^b * ((F:ℚ)/2^m) = z := by
  refine ⟨2^(b-m)*F,?_⟩
  push_cast
  rw [show (2:ℚ)^b = 2^(b-m)*2^m by rw [←pow_add,Nat.sub_add_cancel h]]
  field_simp

lemma row_bound (hq : q ≤ n.log2) (d : ℕ) :
    rowGates q d ≤ 256*firstLog n * (n.log2.log2+3 + 2*2^d) := by
  have hqq : q.log2 ≤ n.log2.log2 := by
    by_cases he : q = 0
    · subst q; norm_num
    exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le he).trans hq)
  have he : switches d ≤ 2*2^d := by unfold switches;omega
  apply le_trans (b := 256*(q+9)*(q.log2+3+switches d))
  · unfold rowGates
    nlinarith only [Nat.zero_le q]
  · unfold firstLog
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

theorem row_program (m d : ℕ) (hm : 200 ≤ m)
    (hw : 0 < w) (hk : 0 < K) (hb : constantFactor w K*2^m*(firstLog (m+d))^3 ≤ b)
    (T : Bits (m+d) → ℤ) :
    ∃ r, ReadsAt T w K b r ∧
      r ≤ 256*firstLog (m+d) * ((m+d).log2.log2+3 + 2*2^d) := by
  obtain ⟨q,a,hq,ha,hl,hu,u,ws,_,_,hlen,hread⟩ := full_table m hm
  subst m
  have hlog : q ≤ (a+q+d).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  let g := spacing (a+q) q w K
  let t := g*2^(a+1)
  have ht : t ≤ b := (grid_size (by omega) rfl hu w K).trans
    ((Nat.mul_le_mul_left (constantFactor w K*2^(a+q))
      (Nat.pow_le_pow_left (show q+9 ≤ firstLog (a+q+d) by unfold firstLog;omega) 3)).trans hb)
  have hh := hread g (spacing_gt _ _ _ _) w K hw hk (spacing_ge _ _ _ _)
  choose c hc using fun y => hh (fun z => T (attach (a+q) d y z))
  refine ⟨rowGates q d,?_,row_bound hlog d⟩
  let F := fun x => w * expression g (ordinaryPower q) (tagPower q) u ws
    (c (prefixBits (a+q) d x)) (suffixBits (a+q) d x)
  refine ⟨F,t,(row_cost d g u ws hlen c).scalar w,ht,?_⟩
  intro x
  refine ⟨grid_lift _ ht,?_⟩
  have hr := (hc (prefixBits (a+q) d x) (suffixBits (a+q) d x)).2
  rw [rejoin] at hr
  simpa only [output,Int.cast_pow,Int.cast_ofNat,F,t] using hr
end
end TensorLimits.WalshDecode
