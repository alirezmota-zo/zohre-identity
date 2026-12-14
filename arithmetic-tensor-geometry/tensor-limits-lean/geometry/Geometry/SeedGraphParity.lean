import Geometry.SeedGraph
import Geometry.DigitGraphMax

/-! The parity class is counted on each fixed graph separately. Its
maximum cardinality and VC dimension are taken over all graphs with
at most S vertices. -/
namespace TensorLimits.SeedGraph
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount
open scoped Classical
noncomputable section

variable {S D r m : ℕ}

def scale (D S r : ℕ) := min D (S*min S (2+r).log2)

def realizable (D S r : ℕ) : Set (Set (Fin D → Bool)) :=
  {T | ∃ d ≤ S, ∃ (E I : Type) (_ : Fintype E) (_ : Fintype I)
    (g : Graph (Fin d) E I) (G : DAG g) (k : E → ℚ) (mask : Fin D → E → Bool),
    (∀ e, Valuation (k e) 0) ∧ T = family G k mask r}

def counts (D S r : ℕ) : Set ℕ :=
  {n | ∃ T ∈ realizable D S r, T.ncard = n}

def shattered (D S r : ℕ) : Set ℕ :=
  {j | ∃ T ∈ realizable D S r, ∃ v : Fin j ↪ Fin D,
    ∀ f : Fin j → Bool, ∃ F ∈ T, ∀ i, F (v i) = f i}

theorem corollary_9_6_lower (D S r : ℕ) (hs : 4 ≤ S) :
    ∃ m ∈ shattered D S r, scale D S r ≤ 21*m := by
  obtain ⟨R,C,hc,hs',hsize,hdep,_⟩ := Seeds.parity_capacity_lower D S r hs
  cases C with
  | zero => omega
  | succ N =>
    let m := min D (R*(N+1))
    have hm : m ≤ D := min_le_left _ _
    let v : Fin m ↪ Fin D := ⟨Fin.castLE hm,fun _ _ he => by have h := congrArg Fin.val he; exact Fin.ext h⟩
    refine ⟨m,⟨_,⟨R+(N+1)+1,by omega,Edge R N,Fin R,inferInstance,inferInstance,
      graph R N 1,dag R N 1,coeff 1,mask,unit_coeff (by decide),rfl⟩,v,?_⟩,hsize⟩
    intro t
    let b := fun i : ℕ => if h : i < m then t ⟨i,h⟩ else false
    obtain ⟨θ,hd,hf⟩ := integral R N D (w:=2) (u:=1) (d:=1) (r:=r)
      (by decide) (by decide) (by decide) (by simpa using hdep) b
    refine ⟨fun i => if i.val < R*(N+1) then b i.val else false,⟨θ,hd,hf⟩,?_⟩
    intro i
    have hi := i.isLt.trans_le (show m ≤ R*(N+1) from min_le_right _ _)
    simp [v,hi,b,i.isLt]

theorem bounded_counts (D S r : ℕ) : ∀ n ∈ counts D S r, n ≤ 2^(24*scale D S r) := by
  rintro n ⟨T,⟨d,hd,E,I,fe,fi,g,G,k,mask,hu,rfl⟩,rfl⟩
  apply (corollary_9_6_upper G k hu mask r).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Fintype.card_fin,Nat.mul_assoc]
  have hm := Nat.mul_le_mul hd (min_le_min hd (le_refl (2+r).log2))
  unfold scale
  omega

theorem shattered_count (hm : m ∈ shattered D S r) :
    ∃ n ∈ counts D S r, 2^m ≤ n := by
  obtain ⟨T,hT,v,hv⟩ := hm
  exact ⟨T.ncard,⟨T,hT,rfl⟩,DigitGraph.shattering_implies_count T v hv⟩

/-- Corollary 9.6. The VC and output maxima are both attained, possibly
on different graphs. Cardinalities are compared without rounding logs. -/
theorem corollary_9_6 (D S r : ℕ) (hs : 4 ≤ S) :
    ∃ v n, IsGreatest (shattered D S r) v ∧ IsGreatest (counts D S r) n ∧
      scale D S r ≤ 21*v ∧ 2^v ≤ n ∧ n ≤ 2^(24*scale D S r) ∧ v ≤ 24*scale D S r := by
  obtain ⟨m,hm,hl⟩ := corollary_9_6_lower D S r hs
  have hc := bounded_counts D S r
  have hv (j : ℕ) (hj : j ∈ shattered D S r) : j ≤ 24*scale D S r := by
    obtain ⟨n,hn,he⟩ := shattered_count hj
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (he.trans (hc _ hn))
  obtain ⟨v,vmax⟩ := DigitGraph.greatest _ _ hv ⟨m,hm⟩
  obtain ⟨j,hj,hv'⟩ := shattered_count vmax.1
  obtain ⟨n,nmax⟩ := DigitGraph.greatest _ _ hc ⟨j,hj⟩
  exact ⟨v,n,vmax,nmax,hl.trans (Nat.mul_le_mul_left _ (vmax.2 hm)),hv'.trans (nmax.2 hj),
    hc _ nmax.1,hv _ vmax.1⟩

end
end TensorLimits.SeedGraph
