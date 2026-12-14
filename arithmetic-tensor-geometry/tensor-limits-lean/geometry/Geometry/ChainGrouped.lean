import Geometry.ChainLead
import Geometry.ChainRows

/-! # Reusing interpolation channels in each refined group -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Depth Walsh Interpolation Matrix Finset Isolation
open scoped Classical
variable {n q a B d H R : ℕ}

/-- The same integer interpolation list suffices for every weight class.
The channel selection may depend on the remainder of the group index. -/
lemma cGroup_integer {J : ℕ} {u : Fin q → ℤ} (hu : ∀ i, 0 < u i)
    (hd : a ≤ d) (hd' : d+1 ≤ 2^H) {C : Tag q → ℕ}
    (hC : ∀ z, 0 < C z) (hC' : ∀ z, C z ≤ 2^R)
    {ws : List (Draw q (2^B))} (p : Fin (2^q) ≃ Tag q)
    (hsol : ∀ i : Fin (2^(a+1)), Solves (rowPicker p) (walshMatrix a u i.val) ws n)
    (F : Bits (a+q) → Col a J → ℤ) (pick : ℕ → Fin ws.length → Fin J)
    (hF : ∀ x (j : Col a ws.length),
      F x (pick (wt (rightBits x)) j.1,j.2) = cLeading d C ws x j)
    (t : ℕ) (ht : t < (q+1)*2^(a+1)) (z : Bits (a+q) → ℤ) :
    ∃ (c : Col a J → ℤ) (r : ℤ), ∀ x : Bits (a+q), cGroup u x=t →
      total (fun j => F x j * c j) univ.toList = (1+2*r)*2^(n+H*(a+q)+R)*z x := by
  have hdiv : t/(q+1) < 2^(a+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by rwa [Nat.mul_comm])
  obtain ⟨b,r,hb⟩ := cLeading_integer hu hd hd' hC hC' p (hsol ⟨_,hdiv⟩) z
  obtain ⟨c,hc⟩ := extend_col (pick (t%(q+1))) b
  refine ⟨c,r,fun x hx => ?_⟩
  have hrow : addr u x = t/(q+1) := by rw [←hx,cGroup_div]
  have hres : t%(q+1) = wt (rightBits x) := by rw [←hx,cGroup_mod]
  rw [hc (F x),hres,←hb x hrow]
  simp_rw [hF]

end TensorLimits.WalshDecode
