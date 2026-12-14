import Geometry.SeedGraph
import Geometry.DigitGraph

/-! An integral graph reading is on every dyadic grid. -/
namespace TensorLimits.SeedGraph

theorem attained (D S R C b r d : ℕ) (w u : ℤ) (K : ℚ) (hw : 2 ≤ w) (hu : u%2 = 1)
    (hwu : w = 2^d*u) (hk : 0 < K) (hc : 0 < C) (hs : R+C+1 ≤ S)
    (hr : ∀ j : ℕ, j < C → ∀ p : Seeds.Tree j, d*p.den ≤ r) :
    DigitGraph.Attained D S (min D (R*C)) b r w K := by
  cases C with
  | zero => omega
  | succ N =>
    refine ⟨min_le_left _ _,_,hs,Edge R N,Fin R,inferInstance,inferInstance,
      graph R N d,dag R N d,coeff u,mask,unit_coeff hu,?_⟩
    intro t
    let F := fun i : Fin D => if i.val < R*(N+1) then t i.val else false
    obtain ⟨θ,hd,hf⟩ := integral R N D hw hu hwu hr t
    refine ⟨F,⟨θ,hd,?_⟩,fun i hi => if_pos (by omega)⟩
    intro i
    obtain ⟨f,hc',z,hz,he⟩ := hf i
    refine ⟨f,hc',?_,?_⟩
    · rw [hz]
      exact ⟨(2:ℤ)^b*z,by push_cast; rfl⟩
    · rw [hz]
      refine ⟨z/w,?_⟩
      change z%w = Seeds.bit (F i) at he
      have hn := Int.emod_add_mul_ediv z w
      rw [he] at hn
      unfold Seeds.bit at hn
      rw [hn,sub_self]
      have h : 0 ≤ (1:ℚ)/K := by positivity
      exact ⟨neg_nonpos.mpr h,h⟩

end TensorLimits.SeedGraph
