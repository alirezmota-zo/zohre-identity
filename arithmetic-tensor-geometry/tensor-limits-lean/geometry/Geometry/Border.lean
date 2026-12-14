import TensorLimits.Persistence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Complex closure for modular border readings

The Gaussian-rational approximation predicate from the integer development
is equivalent to membership in the complex Euclidean closure of sums of r
products. The finite product topology is used on the array space.
-/
noncomputable section
namespace TensorLimits.ComplexBorder
open TensorLimits.Blocks TensorLimits.Persistence

variable {n r : ℕ}

abbrev ComplexCube (n : ℕ) := Fin n → Fin n → Fin n → ℂ
abbrev Parameters (α : Type) (n r : ℕ) := Fin r → Fin 3 → Fin n → α

def embed (z : G) : ℂ := ⟨z.1,z.2⟩
def lift (T : Cube n) : ComplexCube n := fun i j k => ↑(T i j k)
def imageG (T : GCube n) : ComplexCube n := fun i j k => embed (T i j k)
def mapG (p : Parameters G n r) : Parameters ℂ n r :=
  fun l s i => embed (p l s i)

def synthesize (p : Parameters ℂ n r) : ComplexCube n :=
  fun i j k => ∑ l : Fin r, (p l 0 i) * (p l 1 j) * (p l 2 k)

def EuclideanBorder (T : Cube n) (r : ℕ) : Prop :=
  lift T ∈ closure (Set.range (synthesize (n:=n) (r:=r)))

theorem embed_add (a b : G) : embed (add a b) = embed a + embed b := by
  apply Complex.ext <;> simp [embed, add]

theorem embed_mul (a b : G) : embed (mul a b) = embed a * embed b := by
  apply Complex.ext <;> simp [embed, mul]

theorem embed_dist (a : G) (b : ℚ) :
    (distSq a b : ℝ) = dist (b : ℂ) (embed a) ^ 2 := by
  rw [dist_comm, dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [distSq, embed]

theorem dense_embed : DenseRange embed := by
  have h : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact DenseRange.comp Complex.equivRealProdCLM.symm.surjective.denseRange
    (h.prodMap h) Complex.equivRealProdCLM.symm.continuous

theorem dense_parameters : DenseRange (mapG (n:=n) (r:=r)) := by
  have h : DenseRange (fun f : Fin n → G => fun i => embed (f i)) :=
    DenseRange.piMap (f:=fun _ => embed) (fun _ => dense_embed)
  have h' : DenseRange (fun f : Fin 3 → Fin n → G => fun j i => embed (f j i)) :=
    DenseRange.piMap (f:=fun _ => fun f : Fin n → G => fun i => embed (f i)) (fun _ => h)
  exact DenseRange.piMap (f:=fun _ => fun f : Fin 3 → Fin n → G =>
    fun j i => embed (f j i)) (fun _ => h')

theorem continuous_synthesize : Continuous (synthesize (n:=n) (r:=r)) := by
  unfold synthesize
  fun_prop

theorem gaussian_to_complex {T : GCube n} (h : GaussianCP T r) :
    imageG T ∈ Set.range (synthesize (n:=n) (r:=r)) := by
  induction h with
  | zero =>
    refine ⟨0, ?_⟩
    funext i j k
    apply Complex.ext <;> simp [synthesize, imageG, embed]
  | @cons A s x y z hA ih =>
    obtain ⟨p,hp⟩ := ih
    let u : Fin 3 → Fin n → ℂ := fun t i =>
      embed (if t = 0 then x i else if t = 1 then y i else z i)
    refine ⟨Fin.cons u p, ?_⟩
    funext i j k
    have hijk := congrFun (congrFun (congrFun hp i) j) k
    unfold synthesize imageG at *
    rw [Fin.sum_univ_succ]
    simp [u, hijk, embed_add, embed_mul]

def gaussianOutputs (n r : ℕ) : Set (ComplexCube n) :=
  {U | ∃ A : GCube n, GaussianCP A r ∧ imageG A = U}

theorem rational_parameters (p : Parameters G n r) :
    synthesize (mapG p) ∈ gaussianOutputs n r := by
  induction r with
  | zero =>
    refine ⟨_, GaussianCP.zero, ?_⟩
    funext i j k
    apply Complex.ext <;> simp [synthesize, imageG, embed]
  | succ s ih =>
    obtain ⟨A,hA,he⟩ := ih (fun l => p l.succ)
    refine ⟨_, GaussianCP.cons (p 0 0) (p 0 1) (p 0 2) hA, ?_⟩
    funext i j k
    have hijk := congrFun (congrFun (congrFun he i) j) k
    unfold synthesize imageG mapG at *
    rw [Fin.sum_univ_succ, embed_add, embed_mul, embed_mul, hijk]

theorem equal_closures :
    closure (gaussianOutputs n r) = closure (Set.range (synthesize (n:=n) (r:=r))) := by
  apply Set.Subset.antisymm
  · apply closure_mono
    rintro _ ⟨T,hT,rfl⟩
    exact gaussian_to_complex hT
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨p,rfl⟩
    have hi : synthesize '' Set.range (mapG (n:=n) (r:=r)) ⊆ gaussianOutputs n r := by
      rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
      exact rational_parameters q
    exact closure_mono hi (image_closure_subset_closure_image continuous_synthesize
      ⟨p,dense_parameters p,rfl⟩)

theorem scaled_distance (a : G) (b : ℚ) (d : ℕ) :
    ((d : ℚ) * distSq a b ≤ 1) ↔ (d : ℝ) * (dist (b : ℂ) (embed a))^2 ≤ 1 := by
  rw [← embed_dist]
  norm_cast

theorem to_closure {T : Cube n} (h : Border T r) : EuclideanBorder T r := by
  unfold EuclideanBorder
  rw [← equal_closures, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (1 / ε^2)
  have hp : 1 < (d:ℝ) * ε^2 := (div_lt_iff₀ (by positivity)).mp hd
  obtain ⟨B,hB,herr⟩ := h d
  refine ⟨imageG B, ⟨B,hB,rfl⟩, ?_⟩
  refine (dist_pi_lt_iff hε).mpr (fun i => (dist_pi_lt_iff hε).mpr (fun j =>
    (dist_pi_lt_iff hε).mpr (fun k => ?_)))
  have he := (scaled_distance _ _ _).mp (herr i j k)
  apply lt_of_not_ge
  intro hn
  exact hp.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hn 2)
    (Nat.cast_nonneg d)).trans he)

theorem of_closure {T : Cube n} (h : EuclideanBorder T r) : Border T r := by
  unfold EuclideanBorder at h
  rw [← equal_closures, Metric.mem_closure_iff] at h
  intro d
  let ε := Real.sqrt (1 / ((d:ℝ) + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hs : (d:ℝ) * ε^2 ≤ 1 := by
    unfold ε
    rw [Real.sq_sqrt (by positivity), ← mul_div_assoc, mul_one,
      div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨_,⟨A,hA,rfl⟩,he⟩ := h ε hε
  refine ⟨A,hA,?_⟩
  intro i j k
  have hc := (dist_pi_lt_iff hε).mp ((dist_pi_lt_iff hε).mp
    ((dist_pi_lt_iff hε).mp he i) j) k
  apply (scaled_distance _ _ _).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hc.le 2)
    (Nat.cast_nonneg d)).trans hs

/-- The exact border-rank predicate used by the persistence argument. -/
theorem border_iff (T : Cube n) (r : ℕ) :
    Border T r ↔ EuclideanBorder T r :=
  ⟨to_closure, of_closure⟩

end TensorLimits.ComplexBorder
