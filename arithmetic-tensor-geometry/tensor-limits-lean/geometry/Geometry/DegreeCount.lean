import Geometry.GraphBound

/-! The independent degree cap for fixed graphs. A topological rank
can be arbitrarily large. Count the nonleaf vertices up to the current rank instead. -/
namespace TensorLimits.GraphCount
noncomputable section
open TensorLimits.Signatures TensorLimits.Records TensorLimits.Weights
open TensorLimits.Depth TensorLimits.Products TensorLimits.Charge
open Finset Real
open scoped Classical

variable {X A E I : Type} {d S : ℕ} {g : Graph (Fin d) E I}

def before (G : DAG g) (v : Fin d) := univ.filter (fun w => w ∉ Set.range g.leaf ∧ G.rank w ≤ G.rank v)

lemma smaller (G : DAG g) (e : E) (v : Fin d) (hv : v ∈ g.kids e) :
    (before G v).card < (before G (g.src e)).card := by
  have h := G.decreases e v hv
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨hi',hi''⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,hi',hi''.trans h.le⟩
  · intro hs
    have hn : g.src e ∉ Set.range g.leaf := by
      rintro ⟨i,hi⟩
      exact Sum.inl_ne_inr (G.exclusive (.inl e) i hi.symm)
    have hh := hs (show g.src e ∈ before G (g.src e) from
      mem_filter.mpr ⟨mem_univ _,hn,le_rfl⟩)
    exact h.not_ge (mem_filter.mp hh).2.2

lemma not_leaf (G : DAG g) (v w : Fin d) (h : w ∈ before G v) : w ∉ Set.range g.leaf :=
  (mem_filter.mp h).2.1

theorem before_card [Fintype I] (G : DAG g) (v : Fin d) :
    (before G v).card ≤ d - Fintype.card I := by
  have hi : Function.Injective g.leaf := fun i j h =>
    Sum.inr.inj (G.exclusive (.inr i) j h)
  have hsub : before G v ⊆ (univ \ univ.image g.leaf) := by
    intro w hw
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    exact not_leaf G v w hw ⟨i,he⟩
  simpa [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hi] using
    card_le_card hsub

def atomPoly (g : Graph (Fin d) E I) (k : E → ℚ) : Sum E I → Poly I
  | .inl e => .c (k e * (2:ℚ)^g.coeff e)
  | .inr i => .v i

def monoTree (g : Graph (Fin d) E I) (k : E → ℚ) : Tree E I → Poly I
  | [] => .c 1
  | a::s => .mul (atomPoly g k a) (monoTree g k s)

def polynomial (G : DAG g) (k : E → ℚ) : Poly I := psum (monoTree g k) (expansions G)

theorem tree_value (g : Graph (Fin d) E I) (k : E → ℚ) (x : I → ℚ) (s : Tree E I) :
    (monoTree g k s).eval x = product (atomValue g k x) s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp only [monoTree,Poly.eval,atomPoly,product,atomValue,ih]

theorem polynomial_value (G : DAG g) (k : E → ℚ) (x : I → ℚ) (f : Fin d → ℚ)
    (hf : Circuit G k x f) : (polynomial G k).eval x = f g.root := by
  rw [← expansion_value G k x f hf g.root (G.rank g.root+1) (by omega)]
  unfold polynomial expansions Records.ordinary
  induction expand G (G.rank g.root+1) g.root with
  | nil => rfl
  | cons a s ih => simp only [psum,Poly.eval,tree_value,Depth.sum,ih]

def deg (p : Poly I) := p.wdeg (fun _ => 1)

lemma degree_append (g : Graph (Fin d) E I) (k : E → ℚ) (s t : Tree E I) :
    deg (monoTree g k (s ++ t)) = deg (monoTree g k s) + deg (monoTree g k t) := by
  induction s with
  | nil => simp [deg,monoTree,Poly.wdeg]
  | cons a s ih =>
    unfold deg at *
    simp only [List.cons_append,monoTree,Poly.wdeg,ih,add_assoc]

lemma tree_degree (G : DAG g) (k : E → ℚ) {v : Fin d} {s : Tree E I} (h : Good g v s) :
    deg (monoTree g k s) ≤ 2^(before G v).card := by
  induction h with
  | input i =>
    simp only [deg,monoTree,Poly.wdeg,atomPoly,Nat.add_zero]
    exact Nat.one_le_pow _ _ (by decide)
  | const e he => simp [deg,monoTree,Poly.wdeg,atomPoly]
  | @unary e v s he _ ih =>
    change 0 + deg (monoTree g k s) ≤ _
    rw [zero_add]
    exact ih.trans (Nat.pow_le_pow_right (by decide) (smaller G e v (by simp [he])).le)
  | @binary e v w s t he _ _ ih jh =>
    change 0 + deg (monoTree g k (s++t)) ≤ _
    rw [zero_add,degree_append]
    have h1 := smaller G e v (by simp [he])
    have h2 := smaller G e w (by simp [he])
    let r := max (before G v).card (before G w).card
    calc
      _ ≤ 2^r + 2^r := Nat.add_le_add
        (ih.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
        (jh.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
      _ = 2^(r+1) := by rw [pow_succ,Nat.mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold r; omega)

theorem internal_degree [Fintype I] (G : DAG g) (k : E → ℚ) :
    deg (polynomial G k) ≤ 2^(d-Fintype.card I) := by
  have h := expansions_good G
  unfold polynomial
  generalize expansions G = L at h ⊢
  induction L with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    apply max_le
    · exact (tree_degree G k (h s (by simp))).trans
        (Nat.pow_le_pow_right (by decide) (before_card G g.root))
    · exact ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))

variable [Fintype A] [Fintype I]

omit [Fintype A] in
theorem polynomial_degree (G : DAG g) (k : E → ℚ) : deg (polynomial G k) ≤ 2^d :=
  (internal_degree G k).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem degree_count (p : A → Poly I) (n : ℕ) (hp : ∀ a, deg (p a) ≤ 2^n)
    (x : X → I → ℚ) (F : X → A → Bool)
    (hf : ∀ y a, Parity ((p a).eval (x y)) (if F y a then 1 else 0)) :
    (Set.range F).ncard ≤ 2^((8+2*n)*Fintype.card I) := by
  by_cases hh : 1 ≤ (Set.range F).ncard
  · let K := fun _ : I => (2:ℝ)^n
    have hk : ∀ i, 1 ≤ K i := fun _ => one_le_pow₀ (by norm_num)
    have hw (a : A) : Weighted (allowed K) (allIndices I) x 1
        (fun y => (p a).eval (x y)) := by
      have hn : 0 < (2:ℕ)^n := by positivity
      have hc := of_poly (K:=fun _ : I => 2^n) (w:=fun _ => 1)
        (fun _ => hn) hn (fun _ => one_mul _) (p a) x
      push_cast at hc
      exact degree_one (by positivity) hc (by exact_mod_cast (show (p a).wdeg _ ≤ _ from hp a))
    have hm := lemma_9_2 (f:=fun a y => F y a) hk hw (fun a y => hf y a) hh
    unfold words at hm
    rw [← Finset.sum_div,← mul_div_assoc,div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))] at hm
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<12) (by norm_num : (12:ℝ)≤2^4)
    rw [Real.log_pow] at hl
    have hb : Real.log (Set.range F).ncard ≤ Real.log ((2:ℝ)^((8+2*n)*Fintype.card I)) := by
      apply hm.trans
      simp only [K,sum_const,card_univ,nsmul_eq_mul,Real.log_mul (by norm_num : (12:ℝ)≠0)
        (by positivity : (2:ℝ)^n ≠ 0),Real.log_pow]
      push_cast at hl ⊢
      nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]
    have ha : 0 < ((Set.range F).ncard:ℝ) := by exact_mod_cast (by omega : 0 < (Set.range F).ncard)
    exact_mod_cast (Real.log_le_log_iff ha (by positivity)).mp hb
  · rw [show (Set.range F).ncard = 0 by omega]
    exact Nat.zero_le _

theorem degree_readings (G : DAG g) (k : E → ℚ) (mask : A → E → Bool) (S : ℕ) :
    (readings G k mask S).ncard ≤ 2^((8+2*d)*Fintype.card I) := by
  let R := readings G k mask S
  let F : R → A → Bool := Subtype.val
  have he : Set.range F = R := by ext y; exact ⟨by rintro ⟨x,rfl⟩; exact x.property,
    fun h => ⟨⟨y,h⟩,rfl⟩⟩
  have hF : ∀ y : R, ∃ x : I → ℚ, Within g k x S ∧ ∀ a, ∃ f : Fin d → ℚ,
      Circuit G (masked k mask a) x f ∧ Parity (f g.root) (if F y a then 1 else 0) :=
    fun y => y.property
  choose x _ hf using hF
  change R.ncard ≤ _
  rw [← he]
  apply degree_count (fun a => polynomial G (masked k mask a)) d
    (fun a => polynomial_degree _ _) x F
  intro y a
  obtain ⟨f,hc,hp⟩ := hf y a
  rw [polynomial_value _ _ _ _ hc]
  exact hp
end
end TensorLimits.GraphCount
