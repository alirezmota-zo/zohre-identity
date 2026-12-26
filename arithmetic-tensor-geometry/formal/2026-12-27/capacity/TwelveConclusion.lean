import WordCollision
import ProbabilityCover
import TwelveBudget

/-! Combining the finite probabilistic bound with selected interpolation. -/
namespace Twelve

variable {v : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℝ}

/-- The mass hypothesis is a count of dependent residues among all possible
coefficient-residue pairs. No size constraint is placed on good residues. -/
theorem coeff_cover (hv : 512 ≤ v) (hr : 32 ≤ r)
    (card : (Fintype.card (Word v):ℝ) = Fintype.card G * r)
    (mass : (∑ p : Coeff v G × G, ind (bad p.1 p.2)) ≤
      (Fintype.card (Coeff v G):ℝ) * Fintype.card G * Real.exp (-(v:ℝ)/8)) :
    ∃ h : Fin 12 → Coeff v G, ∀ z, ∃ l, bad (h l) (hashWord (h l) z) = false := by
  exact word_cover (hashWord : Coeff v G → Word v → G) bad hv hr
    (by simp [Word]) card word_uniform (second_moment G card) mass

/-- Given an address construction lifting independent residues, the choice
of twelve coefficient lists and a common bit budget precedes every target. -/
theorem twelve_cover_budget {I S Z : Type} [Fintype I] [Fintype S] [Nonempty S]
    [Fintype Z] [DecidableEq Z] {x : I → S → Z} {w : ℤ} {K : ℝ}
    (hw : 2 ≤ w) (hK : 256 ≤ K) {R k P : ℕ} (hk : 0 < k) (hrange : k*R ≤ 2048*P)
    (hv : 512 ≤ v) (hr : 32 ≤ r)
    (card : (Fintype.card (Word v):ℝ) = Fintype.card G * r)
    (mass : (∑ p : Coeff v G × G, ind (bad p.1 p.2)) ≤
      (Fintype.card (Coeff v G):ℝ) * Fintype.card G * Real.exp (-(v:ℝ)/8))
    (word : I → Word v) (d : Coeff v G → Address x R (bits w K))
    (lift : ∀ h i, bad h (hashWord h (word i)) = false → (d h).hits i) :
    ∃ h : Fin 12 → Coeff v G, (∀ i, ∃ l, (d (h l)).hits i) ∧
      ∃ b : ℕ, (b:ℝ) ≤ 12288 * scale w K * P / k ∧
        ∀ T : I → ℤ, Reads x w K b T := by
  obtain ⟨h,hh⟩ := coeff_cover hv hr card mass
  have hits (i) : ∃ l, (d (h l)).hits i := by
    obtain ⟨l,hl⟩ := hh (word i)
    exact ⟨l, lift _ _ hl⟩
  exact ⟨h,hits,budget_from_addresses hw hK hk hrange (fun l => d (h l)) hits⟩

#print axioms coeff_cover
#print axioms twelve_cover_budget
end Twelve
