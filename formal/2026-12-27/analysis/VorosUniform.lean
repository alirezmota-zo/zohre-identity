import VorosEstimates

/-!
# Uniform dyadic estimates with separate limits for frequency and block size

Section 6. The sampling, truncated expansion, interference and Riemann
sum bounds are analytic inputs. The upper estimate uses no isolation input.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace Voros
open Real Finset Filter
open scoped Topology

variable {κ : Type} {r : ℕ → ℝ} {F : ℕ → Finset κ} {U : ℕ → κ → ℝ}
  {D : ℕ → κ → ℝ} {f : κ → ℝ} {A B b W : ℝ}

def offsets (N n : ℕ) := log ((n:ℝ)/N)
def topLog (N : ℕ) := 3 * log N / 5

/-- The data preceding the local mean square conclusion. The upper
estimate needs no low-frequency correction bound. -/
def Expansion (r : ℕ → ℝ) (F : ℕ → Finset κ) (U : ℕ → κ → ℝ)
    (D : ℕ → κ → ℝ) (f : κ → ℝ) (B : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ R : ℕ → ℝ,
    Sampled (block N) (F N) (scaled r) R (offsets N) U (D N) f (log N) B (topLog N)

def constant (B : ℝ) := 2 * (4*(100*B) * (2 + log (exp 3 + 1)))^2

theorem upper_uniform (h : Expansion r F U D f B) :
    ∀ᶠ N : ℕ in atTop, ∀ e : Finset ℕ, e ⊆ block N → e.Nonempty →
      ∀ p : ℝ, 1 ≤ p → moment e r p ≤
        constant B * (p + log (2*N/e.card))^2 / log N := by
  filter_upwards [h, eventually_ge_atTop 2] with N hN hn
  obtain ⟨R,H⟩ := hN
  have hL := H.scale
  have hB := H.size
  have hT : 3 ≤ topLog N := by unfold topLog; linarith
  intro e he he' p hp
  have h1 := moment_of_split (by linarith : 1 ≤ 100*B) hT (sampled_split H) he he'
    (by linarith : 0 < log N) (fun i hi => (scales hn r i hi).1) hp
  simpa only [constant, block_card] using h1

/-- The weights, integral approximation and first-ordinate bound need
only hold for each fixed cutoff as N grows. The implied threshold for N
may depend on u. -/
def Projection (F : ℕ → Finset κ) (U : ℕ → κ → ℝ) (f : κ → ℝ) (b W : ℝ) : Prop :=
  ∀ u : ℝ, 3 ≤ u → ∀ᶠ N : ℕ in atTop,
    ∃ (w : ℕ → ℂ) (J I : ℂ), ‖J‖ = b/2 ∧ ‖J-I‖ ≤ 19*b/40 ∧
    ‖I - ∑ i ∈ block N, ((∑ j ∈ low (F N) f u, U i j : ℝ) : ℂ)*w i‖ ≤ b/160 ∧
    (∀ i ∈ block N, ‖w i‖ ≤ W/N)

def Corrected (F : ℕ → Finset κ) (U : ℕ → κ → ℝ) (D : ℕ → κ → ℝ) (f : κ → ℝ)
    (A : ℝ) : Prop :=
  ∀ u : ℝ, 3 ≤ u → ∀ᶠ N : ℕ in atTop,
    Sampling (block N) (low (F N) f u) (fun i j => U i j * (log N-D N j))
      ((block N).card*A)

theorem cutoff_first {δ : ℝ} (hδ : 0 < δ) (A B : ℝ) :
    ∃ u : ℝ, 3 ≤ u ∧ ∀ᶠ N : ℕ in atTop, u ≤ topLog N ∧
      3 * ((B^2+25*A)/(log N)^2 + 100*B*u^2*exp (-u)) ≤ δ := by
  have hg := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (100*B)
  rw [mul_zero] at hg
  obtain ⟨u,hu,hsmall⟩ := ((eventually_ge_atTop (3:ℝ)).and
    (hg.eventually (gt_mem_nhds (show 0 < δ/6 by positivity)))).exists
  refine ⟨u,hu,?_⟩
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (tendsto_const_nhds (x := B^2+25*A)).div_atTop ((tendsto_pow_atTop
    (show 2 ≠ (0:ℕ) by decide)).comp ht)
  filter_upwards [ht.eventually (eventually_ge_atTop (5*u/3)),
    hs.eventually (gt_mem_nhds (show 0 < δ/6 by positivity))] with N hn hn'
  dsimp only [Function.comp_apply] at hn'
  constructor
  · unfold topLog; linarith
  · linarith only [hn', hsmall]

theorem lower_uniform (h : Expansion r F U D f B) (ha : Corrected F U D f A)
    (hi : Projection F U f b W) (hb : 0 < b) (hw : 0 < W) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 1 ≤ p →
      b/(160*W) / log N ≤ moment (block N) r p := by
  obtain ⟨u,hu,hu'⟩ := cutoff_first (show 0 < (b/(160*W))^2 by positivity) A B
  filter_upwards [h, eventually_ge_atTop 2, hu', ha u hu, hi u hu] with N hs hn hn' hA hp
  obtain ⟨R,H⟩ := hs
  obtain ⟨w,J,I,hJ,hI,hS,hW⟩ := hp
  have ht : Isolation (block N) (scaled r) b W := by
    refine ⟨(fun i => ∑ j ∈ low (F N) f u, U i j), w,J,I,hJ,hI,hS,?_,?_⟩
    · simpa only [block_card] using hW
    · refine (local_approximation H hu hn'.1 hA).trans ?_
      rw [mul_comm 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left hn'.2 (by positivity)
  intro p hp'
  have he : (block N).Nonempty := card_pos.mp (by rw [block_card]; omega)
  exact lower_moment he hb hw ht hp' (by linarith [H.scale])
    (fun i hi => (scales hn r i hi).2)

theorem two_sided (h : Expansion r F U D f B) (ha : Corrected F U D f A)
    (hi : Projection F U f b W) (hb : 0 < b) (hw : 0 < W) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 1 ≤ p →
      b/(160*W) / log N ≤ moment (block N) r p ∧
      moment (block N) r p ≤ constant B * (p + log 2)^2 / log N := by
  filter_upwards [lower_uniform h ha hi hb hw, upper_uniform h, eventually_ge_atTop 2]
    with N hlo hhi hn
  intro p hp
  have he : (block N).Nonempty := card_pos.mp (by rw [block_card]; omega)
  have hu := hhi _ (Subset.refl _) he p hp
  have hn' : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [block_card, mul_div_cancel_right₀ _ hn'] at hu
  exact ⟨hlo p hp,hu⟩

theorem large_subsets (h : Expansion r F U D f B) (E : ℕ → Finset ℕ)
    (he : ∀ᶠ N : ℕ in atTop, E N ⊆ block N ∧ (E N).Nonempty)
    (p : ℝ) (hp : 1 ≤ p)
    (hsmall : Tendsto (fun N : ℕ => log ((N:ℝ)/(E N).card) / √(log N)) atTop (𝓝 0)) :
    Tendsto (fun N => moment (E N) r p) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx := (tendsto_const_nhds (x := p + log 2)).div_atTop
    (tendsto_sqrt_atTop.comp ht)
  have hu := ((hx.add hsmall).pow 2).const_mul (constant B)
  rw [zero_add, zero_pow (by decide : 2 ≠ (0:ℕ)), mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun N => by unfold moment; positivity
  filter_upwards [he, upper_uniform h, eventually_ge_atTop 2] with N hE hhi hn
  refine (hhi _ hE.1 hE.2 p hp).trans_eq ?_
  have hn' : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hE' : (0:ℝ) < (E N).card := by exact_mod_cast card_pos.mpr hE.2
  dsimp only [Function.comp_apply]
  rw [mul_div_assoc (2:ℝ), log_mul (by norm_num) (by positivity), ← add_div, div_pow,
    sq_sqrt (log_pos hn').le]
  ring

#print axioms upper_uniform
#print axioms cutoff_first
#print axioms lower_uniform
#print axioms two_sided
#print axioms large_subsets
end Voros
