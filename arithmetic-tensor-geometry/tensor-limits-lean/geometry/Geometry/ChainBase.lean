import Geometry.WalshDecodePower

noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {q : ℕ}

def splits (z : Tag q) := univ.filter (fun p : Tag q × Tag q => ∀ i, (p.1 i || p.2 i) = z i)
def clean (p : Tag q × Tag q) := ∀ i, p.1 i = true → p.2 i = false
def cTree : ℕ → Tag q → ℕ
  | 0, z => if wt z = 1 then 1 else 0
  | f+1, z => (if f = 0 ∧ wt z = 1 then 1 else 0) +
      ∑ p ∈ (splits z).filter clean, cTree f p.1 * cTree f p.2

def injectE (g H : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) (s : ℕ) (z : Tag q) : ℤ :=
  ∑ i, (2:ℤ)^(g * U i - H * s) * v s i * (if z i then 1 else 0)
def tower (g H : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) : ℕ → Tag q → ℤ
  | 0, z => 1 + injectE g H U v 0 z
  | s+1, z => tower g H U v s z * tower g H U v s z + injectE g H U v (s+1) z

def Peel (g H t A : ℕ) (v a : ℤ) : Prop := ∃ r : ℤ, 2^(H*A)*v = 2^(g*t)*(a+2^H*r)

end TensorLimits.WalshDecode
