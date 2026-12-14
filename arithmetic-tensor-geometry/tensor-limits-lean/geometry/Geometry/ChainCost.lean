import Geometry.ChainTerm
import Geometry.WalshTheorem

/-! # Straight-line programs with a shared register of products

The register holds the values of earlier product gates, newest first. Every
new gate multiplies two integral affine combinations of inputs and register
entries. A previous entry can participate in any number of later gates.
The final readout may scale the numerator by a dyadic rational.
-/
noncomputable section
namespace TensorLimits.WalshDecode
open Decode Walsh Finset
open scoped Classical
variable {n a q J : ℕ}

/-- Available integer linear combinations with an optional constant term. -/
inductive Available {n : ℕ} (L : List (Bits n → ℤ)) : (Bits n → ℤ) → Prop where
  | constant (t : ℤ) : Available L (fun _ => t)
  | bit (i : Fin n) : Available L (fun x => if mask x i then 1 else 0)
  | stored {f} : f ∈ L → Available L f
  | scalar {f} (t : ℤ) : Available L f → Available L (fun x => t*f x)
  | add {f h} : Available L f → Available L h → Available L (fun x => f x + h x)

/-- Each cons cell is one multiplication gate. -/
inductive Program {n : ℕ} : List (Bits n → ℤ) → Prop where
  | start : Program []
  | gate {L f h} : Program L → Available L f → Available L h →
      Program ((fun x => f x*h x)::L)

def SharedCost (F : Bits n → ℤ) (r : ℕ) : Prop :=
  ∃ L, Program L ∧ L.length = r ∧ Available L F

lemma SharedCost.scalar {F : Bits n → ℤ} {r : ℕ} (t : ℤ) (h : SharedCost F r) :
    SharedCost (fun x => t*F x) r := by
  obtain ⟨L,hs,hl,hF⟩ := h
  exact ⟨L,hs,hl,hF.scalar t⟩

variable {L M : List (Bits n → ℤ)} {F : Bits n → ℤ}

lemma Available.weaken (h : Available L F) (hl : L ⊆ M) : Available M F := by
  induction h with
  | constant t => exact .constant _
  | bit i => exact .bit _
  | stored h => exact .stored (hl h)
  | scalar t _ ih => exact ih.scalar t
  | add _ _ ih ih' => exact ih.add ih'

/-- Any old tree program can be run from an arbitrary initial register. -/
lemma Cost.extend {r : ℕ} (h : Cost F r) (hl : Program L) :
    ∃ M, Program M ∧ L ⊆ M ∧ M.length = L.length+r ∧ Available M F := by
  induction h generalizing L with
  | constant t => exact ⟨L,hl,List.Subset.refl L,rfl,.constant _⟩
  | bit i => exact ⟨L,hl,List.Subset.refl L,rfl,.bit _⟩
  | scalar t _ ih =>
    obtain ⟨M,hm,hs,he,hf⟩ := ih hl
    exact ⟨M,hm,hs,he,hf.scalar t⟩
  | add _ _ ih ih' =>
    obtain ⟨M,hm,hs,he,hf⟩ := ih hl
    obtain ⟨N,hn,hs',he',hg⟩ := ih' hm
    exact ⟨N,hn,hs.trans hs',by omega,(hf.weaken hs').add hg⟩
  | mul _ _ ih ih' =>
    obtain ⟨M,hm,hs,he,hf⟩ := ih hl
    obtain ⟨N,hn,hs',he',hg⟩ := ih' hm
    refine ⟨_,hn.gate (hf.weaken hs') hg,?_,by rw [List.length_cons];omega,.stored (by simp)⟩
    exact (hs.trans hs').trans (List.subset_cons_of_subset _ (List.Subset.refl _))
  | square _ ih =>
    obtain ⟨M,hm,hs,he,hf⟩ := ih hl
    simp only [pow_two]
    refine ⟨_,hm.gate hf hf,?_,by rw [List.length_cons];omega,.stored (by simp)⟩
    exact hs.trans (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Cost.shared {r : ℕ} (h : Cost F r) : SharedCost F r := by
  obtain ⟨M,hm,_,he,hf⟩ := h.extend .start
  exact ⟨M,hm,by simpa using he,hf⟩

lemma Available.free (h : Cost F 0) (L : List (Bits n → ℤ)) : Available L F := by
  obtain ⟨M,_,he,hf⟩ := h.shared
  rw [List.length_eq_zero_iff.mp he] at hf
  exact hf.weaken (List.nil_subset _)

lemma inject_free (g H : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) (s : ℕ) :
    Cost (fun x : Bits (a+q) => injectE g H U v s (rightBits x)) 0 := by
  have h := Cost.sum (m:=q) (k:=0) (n:=a+q)
    (fun i x => (2:ℤ)^(g*U i-H*s) * v s i * (if rightBits x i then 1 else 0))
    (fun i => Cost.scalar _ (Cost.bit (Fin.natAdd a i)))
  rw [Nat.mul_zero] at h
  exact h

/-- A single run keeps all tower levels through J available. -/
lemma tower_program (g H : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ) (J : ℕ) :
    ∃ L : List (Bits (a+q) → ℤ), Program L ∧ L.length = J ∧
      ∀ i ≤ J, Available L (fun x => tower g H U v i (rightBits x)) := by
  induction J with
  | zero =>
    refine ⟨[],.start,rfl,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    simp only [tower]
    exact (Available.constant 1).add (Available.free (inject_free _ _ _ _ _) _)
  | succ J ih =>
    obtain ⟨L,hl,he,hf⟩ := ih
    refine ⟨_,hl.gate (hf J le_rfl) (hf J le_rfl),by simp [he],fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · simp only [tower]
      exact (Available.stored (by simp)).add (Available.free (inject_free _ _ _ _ _) _)
    · exact (hf i (Nat.le_of_lt_succ hi)).weaken (List.subset_cons_of_subset _ (List.Subset.refl _))

lemma sum_program (f h : Fin J → Bits n → ℤ) (hl : Program L)
    (hf : ∀ i, Available L (f i)) (hh : ∀ i, Available L (h i)) :
    ∃ M, Program M ∧ L ⊆ M ∧ M.length = L.length+J ∧
      Available M (fun x => ∑ i, f i x * h i x) := by
  induction J with
  | zero =>
    refine ⟨L,hl,List.Subset.refl L,rfl,?_⟩
    simpa using (Available.constant (L:=L) 0)
  | succ J ih =>
    obtain ⟨M,hm,hs,he,hg⟩ :=
      ih (fun i => f i.succ) (fun i => h i.succ) (fun i => hf i.succ) (fun i => hh i.succ)
    refine ⟨_,hm.gate ((hf 0).weaken hs) ((hh 0).weaken hs),?_,by simp [he,Nat.add_assoc],?_⟩
    · exact hs.trans (List.subset_cons_of_subset _ (List.Subset.refl _))
    · simp only [Fin.sum_univ_succ]
      exact (Available.stored (by simp)).add
        (hg.weaken (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem chain_factored (G g H d : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ)
    (c : Col a J → ℤ) (x : Bits (a+q)) :
    chainExpression G g H d U v c x =
      (plain G x)^d * ∑ j : Fin J, tower g H U v j.val (rightBits x) *
        linear G (fun i => c (j,i)) x := by
  rw [chainExpression,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Fin.sum_univ_castSucc,linear,mul_add,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp only [chainTerm,ordinary,plain,Fin.val_castSucc,i.isLt,dif_pos]
    ring
  · simp [chainTerm,ordinary,plain]
    ring

/-- The shared tower costs J gates including its final, dispensable square.
A further J gates attach the ordinary affine forms, d gates compute the
ordinary power, and one final gate multiplies the results. -/
theorem chain_cost (G g H d : ℕ) (U : Fin q → ℕ) (v : ℕ → Fin q → ℤ)
    (c : Col a J → ℤ) :
    SharedCost (chainExpression G g H (2^d) U v c) (d+2*J+1) := by
  rw [funext (chain_factored G g H (2^d) U v c)]
  obtain ⟨L,hl,he,hf⟩ := tower_program (a:=a) g H U v J
  obtain ⟨M,hm,_,he',hs⟩ := sum_program
    (fun j : Fin J => fun x => tower g H U v j.val (rightBits x))
    (fun j x => linear G (fun i => c (j,i)) x) hl
    (fun j => hf j.val j.isLt.le) (fun j => Available.free (linear_free _ _) _)
  obtain ⟨N,hn,hs',he'',hp⟩ := ((plain_free G).pow d).extend hm
  exact ⟨_,hn.gate hp (hs.weaken hs'),by rw [List.length_cons];omega,.stored (by simp)⟩

def SharedReadsAt (T : Bits n → ℤ) (w K : ℤ) (b r : ℕ) :=
  ∃ (F : Bits n → ℤ) (t : ℕ), SharedCost F r ∧ t ≤ b ∧ ∀ x,
    let Z := (F x:ℚ) / 2^t
    (∃ z : ℤ, (2:ℚ)^b * Z = z) ∧
    ∃ k : ℤ, 0 ≤ (T x : ℚ) - Z - (w:ℚ)*k ∧
      (T x : ℚ) - Z - (w:ℚ)*k ≤ 1/(K:ℚ)

def SharedReading (T : Bits n → ℤ) (w : ℤ) (K : ℝ) (b r : ℕ) :=
  ∃ (F : Bits n → ℤ) (t : ℕ), SharedCost F r ∧ t ≤ b ∧ ∀ x,
    let Z := (F x:ℚ) / 2^t
    (∃ z : ℤ, (2:ℚ)^b * Z = z) ∧
    ∃ k : ℤ, |(T x:ℝ) - Z - (w:ℝ)*k| ≤ 1/K

theorem shared_real_reading {b r : ℕ} {w : ℤ} {K : ℝ} {T : Bits n → ℤ}
    (hk : 0 < K) (h : SharedReadsAt T w ⌈K⌉ b r) : SharedReading T w K b r := by
  obtain ⟨F,t,hc,ht,he⟩ := h
  refine ⟨F,t,hc,ht,?_⟩
  intro x
  obtain ⟨hz,k,hl,hu⟩ := he x
  refine ⟨hz,k,?_⟩
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at h₁ h₂ ⊢
  exact (abs_of_nonneg h₁).le.trans (h₂.trans (one_div_le_one_div_of_le hk (Int.le_ceil _)))

end TensorLimits.WalshDecode
