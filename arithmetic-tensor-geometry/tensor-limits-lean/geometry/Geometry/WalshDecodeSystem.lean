import Geometry.WalshDecodeLead

/-! # Explicit leading systems for the descending coefficient decoder

All output masks are included. The integer perturbation is free, so
the certificate applies to every lift of the displayed leading rows. -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Depth Walsh Interpolation Matrix Finset Isolation
open scoped Classical
variable {n q a B d e L H h g : ℕ}

def system (u : Fin q → ℤ) (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (ws : List (Draw q (2^B))) (d e h g : ℕ)
    (R : Bits (a+q) → Col a ws.length → ℤ) :
    System (Bits (a+q)) (Col a ws.length) where
  cols := univ.toList
  group := addr u
  A := fun t _ => g*t
  V := fun x j => leading d e ws x j + 2^g * R x j
  B := 2^(a+1)
  b := g*2^(a+1)
  P := g
  h := h
  inside := addr_lt hu hs
  room := Nat.le_mul_of_pos_right _ (by positivity)
  fits := by
    intro t ht j
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ ht
  gap := by
    intro t _ j
    rw [Nat.mul_succ]

lemma system_leading {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (hd : a ≤ d) (he : q ≤ e) (hd' : d+1 ≤ 2^H) (he' : e ≤ 2^H)
    {ws : List (Draw q (2^B))} (p : Fin (2^q) ≃ Tag q)
    (hsol : ∀ i : Fin (2^(a+1)), Solves (rowPicker p) (walshMatrix a u i.val) ws n)
    (R : Bits (a+q) → Col a ws.length → ℤ) :
    (system u hu hs ws d e (n+H*(a+q)) g R).Leading (leading d e ws) := by
  intro t ht z
  exact leading_integer hu hd he hd' he' p (hsol ⟨t,ht⟩) z

lemma system_congruent {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (ws : List (Draw q (2^B))) (hg : h < g)
    (R : Bits (a+q) → Col a ws.length → ℤ) :
    (system u hu hs ws d e h g R).Congruent (leading d e ws) := by
  intro x j
  refine ⟨2^(g-(h+1))*R x j,?_⟩
  change leading d e ws x j + 2^g*R x j = leading d e ws x j + 2^(h+1)*_
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hg]

def ordinaryPower (q : ℕ) := 2^(q+8)
def tagPower (q : ℕ) := 2^(q.log2+1)
def depthCost (n q : ℕ) := 7168*n*(q+9)^3 + (q+9)*n

/-- Every prescribed group offset has a common odd-denominator witness
for all its eligible rows. Congruent lifts, the choice of the modulus and
the target are quantified after the common parameters. -/
theorem decoder_exists (n : ℕ) (hn : 200 ≤ n) :
    ∃ q a : ℕ, 0 < q ∧ a+q = n ∧ 100*2^q ≤ n ∧ n < 200*2^q ∧
    ∃ (u : Fin q → ℤ) (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
        (ws : List (Draw q (2^(4*n)))),
      ws.length = 256*(q+9) ∧
      ∀ g : ℕ, depthCost n q < g → ∀ R : Bits (a+q) → Col a ws.length → ℤ,
        let S := system u hu hs ws (ordinaryPower q) (tagPower q) (depthCost n q) g R
        S.Leading (leading (ordinaryPower q) (tagPower q) ws) ∧ S.Covers ∧
        ∀ w K : ℤ, 0 < w → 0 < K → w*K*2^(depthCost n q+n) ≤ 2^g →
        ∀ T : Bits (a+q) → ℤ, ∃ c : Col a ws.length → ℤ, ∀ x,
          S.readout w c x * (2:ℚ)^(g*2^(a+1)) = ((w * Bits.eval (S.coeff c) x : ℤ) : ℚ) ∧
          ∃ k : ℤ, 0 ≤ (T x : ℚ) - S.readout w c x - (w : ℚ)*k ∧
            (T x : ℚ) - S.readout w c x - (w : ℚ)*k ≤ 1/(K : ℚ) := by
  obtain ⟨q,a,hq,ha,hm,hm',u,hu,hs,p,ws,hlen,hsol⟩ := walsh_simultaneous n hn
  have hd : a ≤ ordinaryPower q := by unfold ordinaryPower; rw [pow_add]; omega
  have he : q ≤ tagPower q := Nat.le_of_lt Nat.lt_log2_self
  have hd' : ordinaryPower q+1 ≤ 2^(q+9) := by
    unfold ordinaryPower
    rw [pow_add,pow_add]
    have : 0 < 2^q := by positivity
    omega
  have he' : tagPower q ≤ 2^(q+9) := by
    unfold tagPower
    have ht : q.log2 < 2^q.log2 := Nat.lt_two_pow_self
    have ht' : 2^q.log2 ≤ q := Nat.log2_self_le (by omega)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨q,a,hq,ha,hm,hm',u,hu,hs,ws,hlen,?_⟩
  intro g hg R S
  have hl : S.Leading (leading (ordinaryPower q) (tagPower q) ws) := by
    have hl := system_leading (g:=g) hu hs hd he hd' he' p hsol R
    rw [show (q+9)*(a+q) = (q+9)*n by rw [ha]] at hl
    exact hl
  have hc : S.Covers := S.leading_covers _ hl (system_congruent hu hs ws hg R)
  refine ⟨hl,hc,?_⟩
  intro w K hw hK hg' T
  apply S.full_reading hc hw hK _ T
  change w*K*2^(depthCost n q+(a+q)) ≤ 2^g
  rwa [ha]

end TensorLimits.WalshDecode
