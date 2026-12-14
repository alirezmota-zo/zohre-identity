import Geometry.WalshDecodeProduct

/-! # Full arithmetic readout of the two-powered-form construction -/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset Interpolation Isolation
open scoped Classical
variable {n a q d e g B h : ℕ}

lemma transform_linear {β : Type} [Fintype β] (c : β → ℤ) (f : β → Bits n → ℤ) (x : Bits n) :
    Bits.transform (fun y => ∑ j, f j y*c j) x = ∑ j, Bits.transform (f j) x*c j := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b
    · simp only [Bits.transform]
      exact ih (fun j y => f j (.cons false y))
    · simp only [Bits.transform,←Finset.sum_sub_distrib,←sub_mul]
      exact ih (fun j y => f j (.cons true y) - f j (.cons false y))

def expression (g d e : ℕ) (u : Fin q → ℤ) (ws : List (Draw q (2^B)))
    (c : Col a ws.length → ℤ) (x : Bits (a+q)) :=
  ∑ j, term g d e u ws j x * c j

theorem system_expression {u : Fin q → ℤ} (hu : ∀ i, 0 < u i) (hs : (∑ i, u i) ≤ 2^a)
    (ws : List (Draw q (2^B))) (g d e h : ℕ) :
    ∃ R : Bits (a+q) → Col a ws.length → ℤ, ∀ c : Col a ws.length → ℤ,
      (system u hu hs ws d e h g R).coeff c = Bits.transform (expression g d e u ws c) := by
  have hr (x : Bits (a+q)) (j : Col a ws.length) :
      ∃ r : ℤ, Bits.transform (term g d e u ws j) x =
        2^(g*addr u x)*(leading d e ws x j+2^g*r) := term_rows hu ws j x
  choose R hR using hr
  refine ⟨R,fun c => ?_⟩
  ext x
  unfold System.coeff expression
  simp only [system]
  rw [total_univ,transform_linear c (term g d e u ws)]
  simp_rw [hR]

def output (g d e : ℕ) (u : Fin q → ℤ) (ws : List (Draw q (2^B)))
    (w : ℤ) (c : Col a ws.length → ℤ) (x : Bits (a+q)) : ℚ :=
  ((w * expression g d e u ws c x:ℤ):ℚ) / (((2:ℤ)^(g*2^(a+1))):ℚ)

/-- Unconditional quantitative version of the full-table reading.
The powers, weights and channel vectors precede the choice of target. -/
theorem full_table (n : ℕ) (hn : 200 ≤ n) :
    ∃ q a : ℕ, 0 < q ∧ a+q = n ∧ 100*2^q ≤ n ∧ n < 200*2^q ∧
    ∃ (u : Fin q → ℤ) (ws : List (Draw q (2^(4*n)))),
      (∀ i, 0 < u i) ∧ (∑ i, u i) ≤ 2^a ∧ ws.length = 256*(q+9) ∧
      ∀ g : ℕ, depthCost n q < g →
      ∀ w K : ℤ, 0 < w → 0 < K → w*K*2^(depthCost n q+n) ≤ 2^g →
      ∀ T : Bits (a+q) → ℤ, ∃ c : Col a ws.length → ℤ, ∀ x,
        let F := expression g (ordinaryPower q) (tagPower q) u ws c x
        let Z := output g (ordinaryPower q) (tagPower q) u ws w c x
        Z * (2:ℚ)^(g*2^(a+1)) = ((w*F:ℤ):ℚ) ∧
        ∃ k : ℤ, 0 ≤ (T x : ℚ) - Z - (w:ℚ)*k ∧
          (T x : ℚ) - Z - (w:ℚ)*k ≤ 1/(K:ℚ) := by
  obtain ⟨q,a,hq,ha,hm,hm',u,hu,hs,ws,hlen,h⟩ := decoder_exists n hn
  refine ⟨q,a,hq,ha,hm,hm',u,ws,hu,hs,hlen,?_⟩
  intro g hg w K hw hK hprec T
  obtain ⟨R,hR⟩ := system_expression hu hs ws g (ordinaryPower q) (tagPower q) (depthCost n q)
  obtain ⟨c,hc⟩ := (h g hg R).2.2 w K hw hK hprec T
  refine ⟨c,fun x => ?_⟩
  have hh := hc x
  unfold System.readout at hh
  simp only [hR,Bits.inversion] at hh
  simpa only [system,output,Int.cast_pow] using hh

end TensorLimits.WalshDecode
