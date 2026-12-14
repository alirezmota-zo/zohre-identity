import Geometry.DigitGraphBounds
import Geometry.SeedGraphRounded

/-! Theorem 9.7 for masked weighted arithmetic DAGs, including existence
of the two maxima. The number of words is stated on the exponential
scale to keep the bounds exact for an empty domain. -/
namespace TensorLimits.DigitGraph

/-- The witness has one fixed mask and graph for all labels. -/
theorem lower_9_7 (D S b r d h : ℕ) (w u : ℤ) (K : ℚ)
    (hs : 4 ≤ S) (hd : 1 ≤ d) (hw : 2 ≤ w) (hu : u%2 = 1) (hwu : w = 2^d*u)
    (hh : 0 < h) (hk : 0 < K) (hK : (w : ℚ)*K ≤ 2^h) :
    ∃ m, scale D S b r ≤ (d+2)*(21+6*h)*m ∧ Attained D S m b r w K :=
  from_seed D S b r d h w K hs hd hw hh hk hK
    (fun R C hc hs' hr => SeedGraph.attained D S R C b r d w u K hw hu hwu hk hc hs' hr)

/-- For every fixed even modulus and tolerance below 1/2, both the
largest VC dimension v and logarithm of the largest word count n have
order min(D, S (min(b,r) + min(S, floor(log₂(2+r))))). -/
theorem theorem_9_7 (w : ℤ) (K : ℚ) (hw : 2 ≤ w) (he : w%2 = 0) (hk : 2 < K) :
    ∃ c : ℕ, 0 < c ∧ ∀ D S b r, 4 ≤ S →
      ∃ v n, IsGreatest (shattered D S b r w K) v ∧ IsGreatest (counts D S b r w K) n ∧
        scale D S b r ≤ c*v ∧ v ≤ 76*scale D S b r ∧
        2^v ≤ n ∧ n ≤ 2^(76*scale D S b r) := by
  obtain ⟨d,h,u,hd,hu,hwu,hh,hK⟩ := choose_constants w K hw he
  refine ⟨(d+2)*(21+6*h),by positivity,?_⟩
  intro D S b r hs
  obtain ⟨m,hm,hM⟩ := lower_9_7 D S b r d h w u K hs hd hw hu hwu hh
    (lt_trans (by norm_num) hk) hK
  obtain ⟨v,n,hv,hn,hv',hn',hnmax,hvmax⟩ := attained_maxima (by omega) he hk hM
  exact ⟨v,n,hv,hn,hm.trans (Nat.mul_le_mul_left _ hv'),hvmax,hn',hnmax⟩

end TensorLimits.DigitGraph
