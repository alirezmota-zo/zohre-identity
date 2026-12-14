import Geometry.ChainGrouped
import Geometry.ChainSystem
import Geometry.ChainCost
import Geometry.ChainBounds
import Geometry.ChainSelect

/-! # Complete readings from a common squaring chain

The row witnesses use different channel selections at different exceptional
weights. A single set of inputs and one straight-line program realize them.
-/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Depth Walsh Interpolation Matrix Finset Isolation
open scoped Classical

theorem chain_table (n : ℕ) (hn : 200 ≤ n) (w K : ℤ) (hw : 0 < w) (hk : 0 < K)
    (T : Bits n → ℤ) :
    ∃ q a : ℕ, a+q=n ∧ 100*2^q ≤ n ∧ n < 200*2^q ∧
      SharedReadsAt T w K (chainG n q w K*((q+1)*2^(a+1))) (q+8+2*chainLength q+1) := by
  obtain ⟨q,a,_,ha,hm,hm',u,hu,hs,p,ws,hlen,hsol⟩ := walsh_simultaneous n hn
  subst n
  refine ⟨q,a,rfl,hm,hm',?_⟩
  let g := chainG (a+q) q w K
  let h := chainDepth (a+q) q
  let P := chainP (a+q) q w K
  have hg : (h+1)*chainLength q + P ≤ g := le_rfl
  have hd : a ≤ ordinaryPower q := by unfold ordinaryPower; rw [pow_add]; omega
  have hd' : ordinaryPower q+1 ≤ 2^(q+9) := by
    unfold ordinaryPower
    rw [pow_add,pow_add]
    have : 0 < 2^q := by positivity
    omega
  have hp : w*K*2^(h+(a+q)) ≤ 2^P := (chain_bounds (a+q) a q hn rfl hm hm' w K hw hk).1
  obtain ⟨v,F,R,C,pick,hC,hC',hF,he⟩ :=
    select_rows hu hlen ((Nat.le_add_right ..).trans hg) a (ordinaryPower q)
  let S := chainSystem u hu hs h P g hg F R
  have hl : S.Leading F := cGroup_integer hu hd hd' hC hC' p hsol F pick hF
  have hc : S.Covers := S.leading_covers F hl (chainSystem_congruent u hu hs h P g hg F R)
  obtain ⟨c,hr⟩ := S.full_reading hc hw hk hp T
  have hcoeff : S.coeff c =
      Bits.transform (chainExpression (g*(q+1)) g (h+1) (ordinaryPower q) (Utag u) v c) :=
    chainSystem_coeff u hu hs h P g hg F R he c
  refine ⟨_,_,(chain_cost (g*(q+1)) g (h+1) (q+8) (Utag u) v c).scalar w,le_rfl,?_⟩
  intro x
  refine ⟨grid_lift _ le_rfl,?_⟩
  have hread := (hr x).2
  unfold System.readout at hread
  rw [hcoeff,Bits.inversion] at hread
  simpa only [S,chainSystem,Int.cast_pow,Int.cast_ofNat,ordinaryPower] using hread

end TensorLimits.WalshDecode
