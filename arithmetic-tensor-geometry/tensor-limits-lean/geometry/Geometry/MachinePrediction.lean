import Geometry.MachineTime
import Geometry.MachineBase
import Geometry.MachineCircuits

/-! # From randomized machine predictions to arithmetic readings

The random source is an arbitrary finite nonempty set with the uniform law.
A bounded run can only access finitely many coin slots. After fixing a tape,
each initial symbol is constant or a function of one input bit. The possible
complements of the input bits are computed once and shared.
-/

noncomputable section
namespace TensorLimits.Machine
open Filter Finset
open scoped Classical
variable {I Q Γ Ω : Type} {n t b s D : ℕ} {η K : ℝ} {w : ℤ}

abbrev Address (n : ℕ) := Fin n → Bool

def Simulates (m : Machine I Q Γ) (C : ℕ) : Prop :=
  ∀ {X : Type} (c : X → Config I Q Γ) (t : ℕ), 1 ≤ t → ∀ L : Set (X → Prop),
    (fun _ => True) ∈ L → (fun _ => False) ∈ L → (∀ x i, (c x).head i = 0) →
    (∀ x y, (c x).state = (c y).state) →
    (∀ i j a, (fun x => (c x).tape i j = a) ∈ L) →
    ∃ M, Adds L M (C*t*(t.log2+1)) ∧ (fun x => signal m t (c x)) ∈ M

def Initial (c : Address n → Config I Q Γ) : Prop :=
  (∀ x i, (c x).head i = 0) ∧ (∀ x y, (c x).state = (c y).state) ∧
  ∀ i j, (∃ a, ∀ x, (c x).tape i j = a) ∨
    ∃ (k : Fin n) (φ : Bool → Γ), ∀ x, (c x).tape i j = φ (x k)

def sources (n : ℕ) : Set (Address n → Prop) :=
  {p | p = (fun _ => True) ∨ p = (fun _ => False) ∨ ∃ i, p = (fun x => x i = true)}

def rationalInputs (n : ℕ) : Set (Address n → ℚ) :=
  {F | (∃ c, F = (fun _ => c)) ∨ ∃ i, F = (fun x => if x i then 1 else 0)}

lemma sources_cost (f : Address n → Prop) (hf : f ∈ sources n) : bit f ∈ rationalInputs n := by
  rcases hf with rfl|rfl|⟨i,rfl⟩
  · exact Or.inl ⟨1,by ext; simp [bit]⟩
  · exact Or.inl ⟨0,by ext; simp [bit]⟩
  · exact Or.inr ⟨i,by ext; simp [bit]⟩

lemma initial_symbols {c : Address n → Config I Q Γ} (hc : Initial c) :
    ∃ L, Adds (sources n) L n ∧ ∀ i j a, (fun x => (c x).tape i j = a) ∈ L := by
  obtain ⟨L,hL,hl⟩ := batch (L:=sources n) (r:=1) (fun i : Fin n => fun x => ¬ x i = true)
    (fun i => ⟨_,Adds.neg (f:=fun x => x i = true) (Or.inr (Or.inr ⟨i,rfl⟩)),Set.mem_insert _ _⟩)
  simp only [Fintype.card_fin,one_mul] at hL
  refine ⟨L,hL,fun i j a => ?_⟩
  have ht : (fun _ => True) ∈ L := hL.sub (Or.inl rfl)
  have hf : (fun _ => False) ∈ L := hL.sub (Or.inr (Or.inl rfl))
  rcases hc.2.2 i j with ⟨a',ha⟩ | ⟨k,φ,hφ⟩
  · by_cases h : a' = a
    · simpa only [ha,h,eq_self] using ht
    · simpa only [ha,h] using hf
  · have hk : (fun x => x k = true) ∈ L := hL.sub (Or.inr (Or.inr ⟨k,rfl⟩))
    suffices ∃ p ∈ L, (fun x => (c x).tape i j = a) = p by
      obtain ⟨p,hp,he⟩ := this
      exact he.symm ▸ hp
    by_cases h₀ : φ false = a <;> by_cases h₁ : φ true = a
    · refine ⟨_,ht,?_⟩
      funext x; rw [hφ]; cases x k <;> simp [h₀,h₁]
    · refine ⟨_,hl k,?_⟩
      funext x; rw [hφ]; cases x k <;> simp [h₀,h₁]
    · refine ⟨_,hk,?_⟩
      funext x; rw [hφ]; cases x k <;> simp [h₀,h₁]
    · refine ⟨_,hf,?_⟩
      funext x; rw [hφ]; cases x k <;> simp [h₀,h₁]

def correctSet (T : Address n → Bool) (f : Address n → Prop) : Finset (Address n) :=
  univ.filter (fun x => f x ↔ T x = true)

def Forecast (m : Machine I Q Γ) (t : ℕ) (T : Address n → Bool) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (c : Ω → Address n → Config I Q Γ),
    (∀ r, Initial (c r)) ∧
      Fintype.card Ω * ((1/2+η)*2^n) ≤
        ∑ r, ((correctSet T (fun x => signal m t (c r x))).card : ℝ)

lemma choose_tape {m : Machine I Q Γ} {T : Address n → Bool} (hp : Forecast m t T η) :
    ∃ c : Address n → Config I Q Γ, Initial c ∧
      (1/2+η)*2^n ≤ ((correctSet T (fun x => signal m t (c x))).card : ℝ) := by
  obtain ⟨Ω,hΩ,hne,c,hc,hs⟩ := hp
  by_contra! h
  have hl := sum_lt_sum_of_nonempty (univ_nonempty (α:=Ω)) (fun r _ => h _ (hc r))
  simp only [sum_const,card_univ,nsmul_eq_mul] at hl
  exact hs.not_gt hl

def Feasible (T : Address n → Bool) (b : ℕ) (η : ℝ) (w : ℤ) (K : ℝ) (s : ℕ) : Prop :=
  0 < s ∧ ∃ A, Arith (rationalInputs n) A s ∧ ∃ F ∈ A,
    (∀ x : Address n, ∃ z : ℤ, 2^b * F x = (z:ℚ)) ∧
      ∃ U : Finset (Address n), (1/2+η)*2^n ≤ (U.card:ℝ) ∧
        ∀ x ∈ U, ∃ z : ℤ, |(F x:ℝ) - (if T x then 1 else 0) - w*z| ≤ 1/K

def ST (T : Address n → Bool) (b : ℕ) (η : ℝ) (w : ℤ) (K : ℝ) :=
  sInf {s | Feasible T b η w K s}

lemma exact_feasible {T : Address n → Bool} {A : Set (Address n → ℚ)}
    {f : Address n → Prop} (hs : 0 < s) (ha : Arith (rationalInputs n) A s)
    (hf : bit f ∈ A) (hh : (1/2+η)*2^n ≤ ((correctSet T f).card:ℝ)) (b : ℕ) (w : ℤ) (hk : 0 ≤ K) :
    Feasible T b η w K s := by
  refine ⟨hs,A,ha,_,hf,?_,correctSet T f,hh,?_⟩
  · intro x
    by_cases hx : f x
    · exact ⟨2^b,by simp [bit,hx]⟩
    · exact ⟨0,by simp [bit,hx]⟩
  · intro x hx
    have he := (mem_filter.mp hx).2
    refine ⟨0,?_⟩
    cases ht : T x <;> simp [bit,he,ht,inv_nonneg.mpr hk]


/-- Uniform over input lengths, truth tables, agreement thresholds and reading parameters. -/
def Predicts (m : Machine I Q Γ) (D : ℕ) : Prop :=
  ∀ {n t : ℕ} {T : Address n → Bool} {η : ℝ}, 2 ≤ n → n ≤ t → Forecast m t T η →
    ∀ (b : ℕ) (w : ℤ) (K : ℝ), 0 ≤ K →
      Feasible T b η w K (ST T b η w K) ∧ ST T b η w K ≤ D*t*(t.log2+1)

theorem prediction_of_simulation (m : Machine I Q Γ) (C : ℕ) (h : Simulates m C) :
    Predicts m (3*(1+C)) := by
  intro n t T η hn ht hp b w K hk
  obtain ⟨c,hc,hh⟩ := choose_tape hp
  obtain ⟨L,hL,hs⟩ := initial_symbols hc
  obtain ⟨M,hM,hf⟩ := h c t (by omega) L (hL.sub (Or.inl rfl))
    (hL.sub (Or.inr (Or.inl rfl))) hc.1 hc.2.1 hs
  obtain ⟨A,hA,hf'⟩ := (hL.trans hM).arith sources_cost
  have he := exact_feasible (by omega) hA (hf' _ hf) hh b w hk
  have hne : Set.Nonempty {s | Feasible T b η w K s} := ⟨_,he⟩
  refine ⟨Nat.sInf_mem hne,(Nat.sInf_le (s:={s | Feasible T b η w K s}) he).trans ?_⟩
  have hl : n ≤ t*(t.log2+1) := ht.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  calc
    _ ≤ 3*(t*(t.log2+1) + C*t*(t.log2+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hl _)
    _ = _ := by ring

theorem prediction_time {m : Machine I Q Γ} {T : Address n → Bool} (h : Predicts m D)
    (hn : 2 ≤ n) (ht : n ≤ t) (hp : Forecast m t T η) (hk : 0 ≤ K) {A : ℕ}
    (hl : 2^(n/2) ≤ A * ST T b η w K) : 2^(n/2) ≤ (2*A*D+1)*n*t :=
  time_bound hn ht hl (h hn ht hp b w K hk).2

theorem no_polynomial {m : Machine I Q Γ} (h : Predicts m D) (d B A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {t : ℕ} {T : Address n → Bool} {η : ℝ} {b : ℕ} {w : ℤ} {K : ℝ},
      n ≤ t → Forecast m t T η → 0 ≤ K → 2^(n/2) ≤ A * ST T b η w K → B*n^d < t := by
  filter_upwards [excludes_polynomial d B A D,eventually_ge_atTop 2] with n hn hn'
  intro t T η b w K ht hp hk hl
  exact hn t _ ht hl (h hn' ht hp b w K hk).2

end TensorLimits.Machine
