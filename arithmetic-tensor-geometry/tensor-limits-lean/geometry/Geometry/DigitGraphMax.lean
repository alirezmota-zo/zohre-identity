import Geometry.DigitGraphUpper
import Mathlib.Data.Nat.Find

/-! Attained logarithmic cardinality and VC bounds. The union over
graphs is taken after counting the outputs of each graph. -/
namespace TensorLimits.DigitGraph
open TensorLimits.Records TensorLimits.Depth TensorLimits.GraphCount
open scoped Classical
noncomputable section

variable {S D b r m : ℕ} {w : ℤ} {K : ℚ}

/-- The possible word classes of fixed graphs. -/
def realizable (D S b r : ℕ) (w : ℤ) (K : ℚ) : Set (Set (Fin D → Bool)) :=
  {T | ∃ d ≤ S, ∃ (E I : Type) (_ : Fintype E) (_ : Fintype I)
    (g : Graph (Fin d) E I) (G : DAG g) (k : E → ℚ) (mask : Fin D → E → Bool),
    (∀ e, Valuation (k e) 0) ∧ T = complete G k mask w K b r}

/-- Cardinalities of the complete reading classes, one per graph. -/
def counts (D S b r : ℕ) (w : ℤ) (K : ℚ) : Set ℕ :=
  {n | ∃ T ∈ realizable D S b r w K, T.ncard = n}

/-- The sizes of sets shattered by a fixed graph. -/
def shattered (D S b r : ℕ) (w : ℤ) (K : ℚ) : Set ℕ :=
  {j | ∃ T ∈ realizable D S b r w K, ∃ v : Fin j ↪ Fin D,
    ∀ f : Fin j → Bool, ∃ F ∈ T, ∀ i, F (v i) = f i}

theorem attained_shatters (h : Attained D S m b r w K) :
    m ∈ shattered D S b r w K := by
  obtain ⟨hm,d,hd,E,I,fe,fi,g,G,k,mask,hk,h⟩ := h
  let v : Fin m ↪ Fin D := ⟨Fin.castLE hm,Fin.castLE_injective hm⟩
  refine ⟨_,⟨d,hd,E,I,fe,fi,g,G,k,mask,hk,rfl⟩,v,?_⟩
  intro t
  obtain ⟨F,hf,he⟩ := h (fun i => if hi : i < m then t ⟨i,hi⟩ else false)
  refine ⟨F,hf,fun i => ?_⟩
  simpa [v,i.isLt] using he (v i) i.isLt

theorem bounded_counts (hs : 1 ≤ S) (hw : w % 2 = 0) (hk : 2 < K) :
    ∀ n ∈ counts D S b r w K, n ≤ 2^(76*scale D S b r) := by
  rintro n ⟨T,⟨d,hd,E,I,fe,fi,g,G,k,mask,hu,rfl⟩,rfl⟩
  exact complete_cap G k hu mask b r hs hd hw hk

theorem shattered_count (hm : m ∈ shattered D S b r w K) :
    ∃ n ∈ counts D S b r w K, 2^m ≤ n := by
  obtain ⟨T,hT,v,hv⟩ := hm
  exact ⟨T.ncard,⟨T,hT,rfl⟩,shattering_implies_count T v hv⟩

lemma greatest (U : Set ℕ) (c : ℕ) (h : ∀ j ∈ U, j ≤ c) (hn : U.Nonempty) :
    ∃ M, IsGreatest U M := by
  obtain ⟨i,hi⟩ := hn
  exact ⟨Nat.findGreatest (fun j => j ∈ U) c,Nat.findGreatest_spec (h i hi) hi,
    fun j hj => Nat.le_findGreatest (h j hj) hj⟩

theorem attained_maxima (hs : 1 ≤ S) (hw : w % 2 = 0) (hk : 2 < K)
    (hm : Attained D S m b r w K) :
    ∃ v n, IsGreatest (shattered D S b r w K) v ∧ IsGreatest (counts D S b r w K) n ∧
      m ≤ v ∧ 2^v ≤ n ∧ n ≤ 2^(76*scale D S b r) ∧ v ≤ 76*scale D S b r := by
  have h := attained_shatters hm
  have hc := bounded_counts (D:=D) (b:=b) (r:=r) hs hw hk
  have hv (j : ℕ) (hj : j ∈ shattered D S b r w K) : j ≤ 76*scale D S b r := by
    obtain ⟨n,hn,he⟩ := shattered_count hj
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (he.trans (hc _ hn))
  obtain ⟨v,vmax⟩ := greatest _ _ hv ⟨m,h⟩
  obtain ⟨j,hj,hv'⟩ := shattered_count vmax.1
  obtain ⟨n,nmax⟩ := greatest _ _ hc ⟨j,hj⟩
  exact ⟨v,n,vmax,nmax,vmax.2 h,hv'.trans (nmax.2 hj),hc _ nmax.1,hv _ vmax.1⟩

end
end TensorLimits.DigitGraph
