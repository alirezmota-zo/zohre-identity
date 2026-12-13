import Zohre.Pairing

/-! The exact number of indices at every upper-half-plane zeta zero. -/
noncomputable section
namespace Zohre

def indexEquiv (s : ℂ) (hs : 0 < s.im) :
    {i : Upper // rho i = s} ≃ Fin (mult s) where
  toFun i := Fin.cast (congrArg mult i.property) i.val.val.val.snd
  invFun k := ⟨⟨⟨⟨s,k⟩, by
    change s ≠ 0
    intro h
    rw [h,Complex.zero_im] at hs
    exact lt_irrefl _ hs⟩,hs⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨⟨t,m⟩,hn⟩,hi⟩,ht⟩
    change t = s at ht
    subst t
    rfl
  right_inv := by intro i; rfl

theorem upper_multiplicity (s : ℂ) (hs : 0 < s.im) (hz : riemannZeta s = 0) :
    Nat.card {i : Upper // rho i = s} = analyticOrderNatAt riemannZeta s := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have h1 : s ≠ 1 := by intro h; simp [h] at hs
  have nt : ¬∃ n : ℕ, s = -2 * (n+1) := by
    rintro ⟨n,rfl⟩
    simp at hs
  have hm := (mult_pos s).mpr (xi_of_zeta hz nt h1)
  let p : Zero := ⟨⟨s,⟨0,hm⟩⟩,h0⟩
  rw [Nat.card_congr (indexEquiv s hs), Nat.card_fin]
  exact zeta_multiplicity p

end Zohre
