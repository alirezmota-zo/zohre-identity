import Geometry.ChainDual
import Geometry.ChainCount
import Geometry.ChainBounds
import Geometry.ChainRows
import Geometry.ChainLead

/-! # Using a different set of heights in each group

Each draw is put in two consecutive linear forms. Groups of weight l
select heights 2j+1+clog 2 l. At these heights the two possible
contributing levels coincide in value, which recovers the original
interpolation matrix up to positive row factors. -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset Interpolation Isolation
open scoped Classical
variable {q g H B : ℕ}

def paired (ws : List (Draw q (2^B))) (s : ℕ) : Fin q → ℤ :=
  if h : (s-1)/2 < ws.length then point (ws.get ⟨(s-1)/2,h⟩) else fun _ => 0

lemma paired_eq (ws : List (Draw q (2^B))) (j : Fin ws.length) :
    paired ws (2*j.val+1) = point (ws.get j) ∧
    paired ws (2*j.val+1+1) = point (ws.get j) := by
  constructor <;> unfold paired <;> rw [dif_pos (by omega)] <;>
    congr 2 <;> ext <;> simp
  omega

def rowCount (z : Tag q) := if wt z = 0 then 1 else cTree (Nat.clog 2 (wt z)) z

lemma rowCount_bounds (z : Tag q) :
    0 < rowCount z ∧ rowCount z ≤ 2^((2*q+1)*(2*q)) := by
  unfold rowCount
  split
  · exact ⟨by decide,by exact Nat.one_le_two_pow⟩
  · obtain ⟨h,h',_⟩ := cLog_limits (wt z) (by omega)
    refine ⟨cTree_pos _ _ h h', (cTree_bound _ _).trans ?_⟩
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ (wt_le z))))

def pickHeight {ws : List (Draw q (2^B))} (hlen : ws.length = 256*(q+9))
    (l : ℕ) (j : Fin ws.length) : Fin (chainLength q) :=
  ⟨2*j.val+1+min (Nat.clog 2 l) q,by unfold chainLength; omega⟩

lemma pick_eq {ws : List (Draw q (2^B))} (hlen : ws.length = 256*(q+9))
    (z : Tag q) (j : Fin ws.length) :
    (pickHeight hlen (wt z) j).val = 2*j.val+1+Nat.clog 2 (wt z) := by
  have h : Nat.clog 2 (wt z) ≤ q :=
    Nat.clog_le_of_le_pow ((wt_le z).trans (Nat.lt_two_pow_self (n:=q)).le)
  simp [pickHeight,min_eq_left h]

lemma choose_lead (U : Fin q → ℕ) (hU : ∀ i, 1 ≤ U i)
    {ws : List (Draw q (2^B))} (hlen : ws.length = 256*(q+9))
    (hg : H*chainLength q ≤ g) (s : Fin (chainLength q)) (z : Tag q) :
    ∃ A : ℤ, Peel g H (grade U z) (cScore s.val (wt z))
      (diff z (tower g H U (paired ws) s.val)) A ∧
      ∀ j, s = pickHeight hlen (wt z) j →
        A = (rowCount z:ℤ)*diagInt (ws.get j) z := by
  have hs : H*s.val+H ≤ g := by
    rw [←Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ s.isLt).trans hg
  by_cases hz : wt z = 0
  · refine ⟨1,by rw [hz,cScore_zero]; exact tower_empty _ _ _ _ _ _ hz,?_⟩
    have hfalse (i : Fin q) : z i = false := by
      have hi : bval (z i) ≤ wt z := single_le_sum (f:=fun i => bval (z i))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      cases he : z i <;> simp [he,hz,bval] at *
    intro j _
    simp [rowCount,hz,diagInt,hfalse]
  by_cases he : ∃ j, s = pickHeight hlen (wt z) j
  · obtain ⟨j,hj⟩ := he
    refine ⟨(rowCount z:ℤ)*diagInt (ws.get j) z,?_,?_⟩
    · have hv := paired_eq ws j
      rw [hj,pick_eq] at hs ⊢
      rw [cScore_full _ _ (by omega) (by omega)]
      have h := tower_dual U hU (paired ws) (2*j.val+1) (Nat.clog 2 (wt z)) (by omega) hs z
      rw [dual_special _ _ (hv.2.trans hv.1.symm),hv.1] at h
      rw [rowCount,if_neg hz]
      exact h
    · intro i hi
      have hval := congrArg Fin.val (hi.symm.trans hj)
      rw [pick_eq,pick_eq] at hval
      rw [show i = j by ext; omega]
  · suffices ∃ A, Peel g H (grade U z) (cScore s.val (wt z))
        (diff z (tower g H U (paired ws) s.val)) A by
      obtain ⟨A,hA⟩ := this
      exact ⟨A,hA,fun j hj => (he ⟨j,hj⟩).elim⟩
    by_cases hs0 : s.val = 0
    · simpa only [hs0,cScore_base,zero_mul] using tower_trivial U hU (paired ws) s.val hs z
    · obtain ⟨u,f,hu,hsf,hc⟩ := cScore_dual s.val (wt z) (by omega) (by omega)
      rw [hc,hsf]
      rw [hsf] at hs
      exact ⟨_,tower_dual U hU (paired ws) u f hu hs z⟩

lemma select_rows {u : Fin q → ℤ} (hu : ∀ i, 0 < u i)
    {ws : List (Draw q (2^B))} (hlen : ws.length = 256*(q+9))
    {g H : ℕ} (hg : H*chainLength q ≤ g) (a d : ℕ) :
    ∃ (v : ℕ → Fin q → ℤ) (F R : Bits (a+q) → Col a (chainLength q) → ℤ)
      (C : Tag q → ℕ) (pick : ℕ → Fin ws.length → Fin (chainLength q)),
      (∀ z, 0 < C z) ∧ (∀ z, C z ≤ 2^((2*q+1)*(2*q))) ∧
      (∀ x (j : Col a ws.length), F x (pick (wt (rightBits x)) j.1,j.2) =
        cLeading d C ws x j) ∧
      (∀ x j, Bits.transform (chainTerm (g*(q+1)) g H d (Utag u) v j) x =
        2^(g*cGroup u x-H*cScore j.1.val (cGroup u x % (q+1)))*(F x j+2^H*R x j)) := by
  have hp : H ≤ g := (Nat.le_mul_of_pos_right H (show 0 < chainLength q by
    unfold chainLength; omega)).trans hg
  choose A hA hval using choose_lead (Utag u) (fun i => by unfold Utag; omega) hlen hg
  choose R hR using fun (x : Bits (a+q)) (j : Col a (chainLength q)) =>
    chain_rows (d:=d) hu hp hg j x _ (hA j.1 (rightBits x))
  refine ⟨paired ws,fun x j => A j.1 (rightBits x) * ff d (leftBits x) j.2,R,
    rowCount,pickHeight hlen,fun z => (rowCount_bounds z).1,fun z => (rowCount_bounds z).2,
    ?_,hR⟩
  intro x j
  exact congrArg (fun b : ℤ => b * ff d (leftBits x) j.2) (hval _ (rightBits x) j.1 rfl)

end TensorLimits.WalshDecode
