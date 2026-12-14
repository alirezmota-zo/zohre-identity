import Discovery.Bound
import Discovery.Copies
import Mathlib.Data.Complex.Basic

/-!
# Arithmetic hypotheses and the finite network conclusion

The diagonal, modulus, denominator, real error, its squared norm and the
partition decompositions are concrete. The final hypotheses are named
propositions. They are proof obligations, not declarations of axioms.
-/

namespace Discovery.Transfer
open Wires Bound Copies Contraction Finset
open scoped Classical
noncomputable section

variable {V A I : Type} [Fintype I] {b q k N r d L : ℕ}

/-- A separated decomposition. The number of terms is the size of I. -/
structure Decomp (I : Type) [Fintype I] {K : Type} [CommSemiring K] (Z : (V → A) → K) where
  s : I → Side V
  l : I → (V → A) → K
  r : I → (V → A) → K
  proper : ∀ i, Proper (s i)
  lhs : ∀ i, Uses (s i) true (l i)
  rhs : ∀ i, Uses (s i) false (r i)
  eqn : ∀ x, Z x = ∑ i, l i x * r i x

variable [Fintype V] [Fintype A]

/-- Error budget in squared norm, allowing a signed weighted diagonal. -/
structure Approx (Z : (V → A) → ℚ) (b q : ℕ) where
  center : V
  weight : A → ℝ
  a : ℝ
  pos : 0 < a
  range : ∀ i, a ≤ |weight i| ∧ |weight i| ≤ 1
  grid : ∀ x, ∃ t : ℤ, (2:ℚ)^b * Z x = t
  G : (V → A) → ℤ
  E : (V → A) → ℝ
  identity : ∀ x, (if same x then weight (x center) else (0:ℝ)) =
    (Z x : ℝ) + (2:ℝ)^q * G x + E x
  error : (∑ x, E x ^ 2) ≤ (a / (100:ℝ)^Fintype.card V)^2 * Fintype.card A

def repeatApprox {Z : (V → A) → ℚ} (H : Approx Z b q) (L : ℕ) :
    Approx (fun x : V → Fin L × A => copies Z x) b q where
  center := H.center
  weight i := H.weight i.2
  a := H.a
  pos := H.pos
  range i := H.range i.2
  grid := by
    intro x
    by_cases h : same (fun v => (x v).1)
    · simpa only [copies, if_pos h] using H.grid (fun v => (x v).2)
    · exact ⟨0, by simp [copies,h]⟩
  G := copies H.G
  E := copies H.E
  identity := by
    intro x
    rw [same_iff]
    by_cases h : same (fun v => (x v).1)
    · simpa only [copies, if_pos h, h, true_and] using H.identity (fun v => (x v).2)
    · simp [copies,h]
  error := by
    letI : Nonempty V := ⟨H.center⟩
    rw [energy L H.E, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left H.error (Nat.cast_nonneg L)

variable {K : Type} [Field K] [Algebra ℚ K]

/-- On multiplying one interpolating scalar per site, the rational
functional tests if all block labels coincide. -/
def Interpolates (V : Type) [Fintype V] (z : Fin L → K) (φ : K →ₗ[ℚ] ℚ) : Prop :=
  ∀ t : V → Fin L, φ (∏ v, z (t v)) = if same t then 1 else 0

def scaled (s : Side V) (sideFlag : Bool) (f : (V → A) → K) (z : Fin L → K)
    (x : V → Fin L × A) : K :=
  (∏ v : {v // s v = sideFlag}, z (x v.val).1) * f (fun v => (x v).2)

omit [Fintype A] [Algebra ℚ K] in
theorem scaled_uses {s : Side V} {sideFlag : Bool} {f : (V → A) → K}
    (h : Uses s sideFlag f) (z : Fin L → K) : Uses s sideFlag (scaled s sideFlag f z) := by
  intro x y he
  unfold scaled
  congr 1
  · exact Fintype.prod_congr _ _ (fun v => by rw [he v.val v.property])
  · exact h _ _ (fun v hv => by rw [he v hv])

omit [Fintype A] [Algebra ℚ K] in
theorem scale_product (s : Side V) (f g : (V → A) → K) (z : Fin L → K)
    (x : V → Fin L × A) :
    scaled s true f z x * scaled s false g z x =
    (∏ v, z (x v).1) * (f (fun v => (x v).2) * g (fun v => (x v).2)) := by
  unfold scaled
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => s v = true)
    (fun v => z (x v).1)]
  have he : (∏ v : {v // ¬ s v = true}, z (x v.val).1) =
      ∏ v : {v // s v = false}, z (x v.val).1 := by
    rw [← Finset.prod_subtype (univ.filter fun v => s v = false)
        (fun v => by simp) (fun v => z (x v).1),
        ← Finset.prod_subtype (univ.filter fun v => s v = false)
        (p := fun v => s v = false) (fun v => by simp) (fun v => z (x v).1)]
  rw [he]
  ring

/-- Direct-sum descent without assuming additivity of partition rank.
The input consists of a decomposition over a finite extension, a basis and
the interpolation functional. -/
def descend {Z : (V → A) → ℚ}
    (T : Decomp I (fun x => algebraMap ℚ K (Z x)))
    (B : Module.Basis (Fin d) ℚ K) (z : Fin L → K)
    (φ : K →ₗ[ℚ] ℚ) (hi : Interpolates V z φ) :
    Decomp (I × Fin d) (fun x : V → Fin L × A => copies Z x) where
  s p := T.s p.1
  l p x := B.repr (scaled (T.s p.1) true (T.l p.1) z x) p.2
  r p x := φ (B p.2 * scaled (T.s p.1) false (T.r p.1) z x)
  proper p := T.proper p.1
  lhs := by
    intro p x y he
    exact congrArg (fun a => B.repr a p.2) (scaled_uses (T.lhs p.1) z x y he)
  rhs := by
    intro p x y he
    exact congrArg (fun a => φ (B p.2 * a)) (scaled_uses (T.rhs p.1) z x y he)
  eqn := by
    intro x
    rw [Fintype.sum_prod_type]
    simp_rw [← split_product B φ, scale_product, ← map_sum, ← Finset.mul_sum,
      ← T.eqn (fun v => (x v).2)]
    rw [mul_comm, ← Algebra.smul_def, map_smul, hi (fun v => (x v).1)]
    by_cases h : same (fun v => (x v).1) <;> simp [copies,h]

/-- The concrete arithmetic predicate for the induction. -/
def Realized (k N b q r : ℕ) : Prop :=
  ∃ (V A I : Type) (v : Fintype V) (a : Fintype A) (i : Fintype I)
    (Z : (V → A) → ℚ), @Fintype.card V v = k ∧ @Fintype.card A a = N ∧
    @Fintype.card I i ≤ r ∧ Nonempty (@Approx V A v a Z b q) ∧
    Nonempty (@Decomp V A I i ℚ _ Z)

def MatrixInput : Prop :=
  ∀ N b q r, 0 < q → Realized 2 N b q r → q*N ≤ 64^2*(b+q)*r

def ContractionInput : Prop :=
  ∀ k N b q r, 2 ≤ k → 0 < q → Realized (k+1) N b q r →
  64^(k+1)*(b+q)*r < q*N → Nonempty (Step Realized k N b q r)

/-- Outstanding field input. Replace the complex solution by one over a
number field, and choose a power basis and interpolation data. -/
def FieldInput (Z : (V → A) → ℚ) : Prop :=
  ∀ (I : Type) [Fintype I], Decomp I (fun x => (Z x : ℂ)) →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (d L : ℕ),
      0 < d ∧ d ≤ Fintype.card V * L ∧
      Nonempty (Decomp I (fun x => algebraMap ℚ K (Z x))) ∧
      Nonempty (Module.Basis (Fin d) ℚ K) ∧
      ∃ (z : Fin L → K) (φ : K →ₗ[ℚ] ℚ), Interpolates V z φ

theorem arithmetic_lower (mat : MatrixInput) (step : ContractionInput)
    {Z : (V → A) → ℚ} (field : FieldInput Z) (H : Approx Z b q)
    (hk : 2 ≤ Fintype.card V) (hq : 0 < q) :
    RankLower (fun x => (Z x : ℂ)) (q * Fintype.card A)
      (Fintype.card V * 64^Fintype.card V * (b+q)) := by
  intro I i s l r hp hl hr he
  obtain ⟨K,Kf,Ka,d,L,hd,hL,⟨T⟩,⟨B⟩,z,φ,hi⟩ :=
    field I ⟨s,l,r,hp,hl,hr,he⟩
  apply complex_bound Realized mat step hk hq
  refine ⟨d,L,hd,hL,V,Fin L × A,I × Fin d, inferInstance, inferInstance, inferInstance,
    (fun x => copies Z x), rfl, ?_, ?_, ⟨repeatApprox H L⟩, ⟨descend T B z φ hi⟩⟩
  · simp
  · simp [mul_comm]

theorem finite_cost [DecidableEq V] {n M : ℕ} {J : Type} [Fintype J] [Nonempty J]
    (mat : MatrixInput) (step : ContractionInput) {Z : (V → A) → ℚ}
    (field : FieldInput Z) (H : Approx Z b q)
    (hk : 2 ≤ Fintype.card V) (hn : Fintype.card A = 2^n) (hq : 0 < q)
    (ws : J → Complete V A ℂ) (hm : Fintype.card J ≤ M)
    (hsum : ∀ x, ∑ j, tensor (ws j) x = (Z x : ℂ))
    {edge : V → V → Prop} {price : V → V → ℝ} {τ : ℝ}
    (opt : Grid.Optimum edge price τ) (hp : ∀ u v, 0 ≤ price u v)
    (support : ∀ j u v, ¬ edge u v → (ws j).dim (u,v) = 1) :
    ∃ j, τ * max (threshold n M b q (Fintype.card V)) 0 ≤ Grid.cost price (caps (ws j)) := by
  apply cost_lower ws opt hp support hq (by omega) hm
  rw [funext hsum, ← hn]
  exact arithmetic_lower mat step field H hk hq

end
end Discovery.Transfer
