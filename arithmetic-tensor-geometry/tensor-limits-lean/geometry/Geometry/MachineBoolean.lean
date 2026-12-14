import Geometry.MachineSimulation
import Geometry.MachineExpected
import Geometry.BooleanBuild

/-! # Compiling the machine simulation into the counted Boolean model -/
noncomputable section
namespace TensorLimits.Machine
open TensorLimits.BooleanPrediction
open TensorLimits.Tails
open scoped Classical

variable {n t r : ℕ} {L M : Set (Address n → Prop)}

def material (P : Bank n) (L : Set (Address n → Prop)) :=
  ∀ f ∈ L, P.Ready (fun x => decide (f x))

lemma material.step {P Q : Bank n} (h : material P L) (hs : Bank.Grows P Q)
    {f : Address n → Prop} (hf : Q.Ready (fun x => decide (f x))) : material Q (insert f L) := by
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl|hg
  · exact hf
  · exact hs _ (h g hg)

lemma Adds.bank (h : Adds L M r) {P : Bank n} (hp : material P L) :
    ∃ Q : Bank n, Q.size ≤ P.size + r ∧ material Q M := by
  induction h generalizing P with
  | refl _ => exact ⟨P,le_rfl,hp⟩
  | trans _ _ ih ih' =>
    obtain ⟨Q,hq,hm⟩ := ih hp
    obtain ⟨R,hr,hn⟩ := ih' hm
    exact ⟨R,by omega,hn⟩
  | mono _ _ ih =>
    obtain ⟨Q,hq,hm⟩ := ih hp
    exact ⟨Q,by omega,hm⟩
  | conj hf hg =>
    obtain ⟨Q,hs,hq,hw⟩ := Bank.gate _ (Or.inl rfl) (hp _ hf) (hp _ hg)
    exact ⟨Q,hq.le,hp.step hs (by simpa using hw)⟩
  | disj hf hg =>
    obtain ⟨Q,hs,hq,hw⟩ := Bank.gate _ (Or.inr (Or.inl rfl)) (hp _ hf) (hp _ hg)
    exact ⟨Q,hq.le,hp.step hs (by simpa using hw)⟩
  | neg hf =>
    obtain ⟨Q,hs,hq,hw⟩ := Bank.gate _ (Or.inr (Or.inr rfl)) (hp _ hf) (hp _ hf)
    exact ⟨Q,hq.le,hp.step hs (by simpa using hw)⟩

lemma source_bank (n : ℕ) : material (Bank.empty n) (sources n) := by
  intro f hf
  rcases hf with rfl|rfl|⟨i,rfl⟩
  · simpa using Bank.constant (Bank.empty n) true
  · simpa using Bank.constant (Bank.empty n) false
  · simpa using Bank.input (Bank.empty n) i

lemma hits_correct (T : Address n → Bool) (f : Address n → Prop) :
    hits (fun x => decide (f x)) T = (correctSet T f).card := by
  unfold hits correctSet
  congr 1
  apply Finset.filter_congr
  intro x _
  by_cases hx : f x <;> simp [hx]

variable {I Q Γ : Type} [Fintype I] [Fintype Q] [Fintype Γ]

theorem boolean_cost (m : Machine I Q Γ) :
    ∃ C : ℕ, ∀ {n t : ℕ} {T : Address n → Bool} {η : ℝ}, 2 ≤ n → n ≤ t →
      Forecast m t T η → η ≤ 1/2 → leastCost T η ≤ C*t*(t.log2+1) := by
  obtain ⟨C,h⟩ := simulation m
  refine ⟨1+C,?_⟩
  intro n t T η hn ht hp hη
  obtain ⟨c,hc,hh⟩ := choose_tape hp
  obtain ⟨L,hL,hs⟩ := initial_symbols hc
  obtain ⟨M,hM,hf⟩ := h c t (by omega) L (hL.sub (Or.inl rfl))
    (hL.sub (Or.inr (Or.inl rfl))) hc.1 hc.2.1 hs
  obtain ⟨P,hP,hw⟩ := (hL.trans hM).bank (source_bank n)
  obtain ⟨B,hB,_,he⟩ := Bank.output (hw _ hf)
  have htpos : 0 < t := by omega
  refine (leastCost_spec T hη).2 ⟨by positivity,P.size,?_,B,hB,?_⟩
  · have hl : n ≤ t*(t.log2+1) := ht.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    refine hP.trans ?_
    simp only [Bank.empty,zero_add]
    linarith
  · rw [he,hits_correct]
    exact hh


theorem boolean_time (m : Machine I Q Γ) :
    ∃ C : ℕ, ∀ {n t : ℕ} {T : Address n → Bool} {η : ℝ}, 2 ≤ n → n ≤ t →
      Forecast m t T η → 0 < η → η ≤ 1/2 → η^2*2^n ≤ 56*n*leastCost T η →
      η^2*2^n ≤ C*(n:ℝ)^2*t := by
  obtain ⟨C,h⟩ := boolean_cost m
  refine ⟨112*C+1,?_⟩
  intro n t T η hn ht hp hη he hl
  by_cases hu : t ≤ 2^n
  · have hlog : t.log2 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (by omega)).trans hu)
    refine hl.trans ?_
    have hcost := (h hn ht hp he).trans
      (Nat.mul_le_mul_left (C*t) (by omega : t.log2+1 ≤ 2*n))
    have hh : 56*n*leastCost T η ≤ (112*C+1)*n^2*t := by
      apply le_trans (Nat.mul_le_mul_left (56*n) hcost)
      exact (show 56*n*(C*t*(2*n)) = 112*C*n^2*t by ring).le.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    exact_mod_cast hh
  · have hh : 2^n ≤ (112*C+1)*n^2*t := (le_of_not_ge hu).trans (Nat.le_mul_of_pos_left _ (by positivity))
    apply le_trans (mul_le_of_le_one_left (by positivity) (show η^2 ≤ 1 by nlinarith))
    exact_mod_cast hh

end TensorLimits.Machine
