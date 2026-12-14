import Geometry.BooleanBuild

/-! # Boolean gate costs for addressing and complete prediction

On the suffix bits, prepare each possible Boolean function once. The address
tree can then refer to the same function at several leaves. A selector gate
here is implemented with two ANDs, one OR and one NOT.
-/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
open TensorLimits.Tails
open scoped Classical
noncomputable section
variable {n j : ℕ}

namespace Bank

/-- The leaves may be arbitrary previously constructed predicates. -/
lemma select (P : Bank n) (ι : Fin j → Fin n) (F : Input j → Input n → Bool)
    (h : ∀ a, P.Ready (F a)) :
    ∃ Q : Bank n, Grows P Q ∧ Q.size+4 = P.size+4*2^j ∧
      Q.Ready (fun x => F (x ∘ ι) x) := by
  induction j generalizing P with
  | zero =>
    have he (x : Input n) : x ∘ ι = Fin.elim0 := Subsingleton.elim _ _
    refine ⟨P,Grows.refl _,by simp,?_⟩
    simp only [he]
    exact h _
  | succ j ih =>
    let ι' := fun i : Fin j => ι i.succ
    obtain ⟨A,hA,ha,h1⟩ := ih P ι' (fun a => F (Fin.cons true a)) (fun _ => h _)
    obtain ⟨B,hB,hb,h0⟩ := ih A ι' (fun a => F (Fin.cons false a))
      (fun _ => (h _).extend hA)
    obtain ⟨Q,hQ,hq,hs⟩ := mux (input B (ι 0)) (h1.extend hB) h0
    refine ⟨Q,hA.trans (hB.trans hQ),by rw [pow_succ]; omega,?_⟩
    convert hs using 1
    funext x
    have he : Fin.cons (x (ι 0)) (x ∘ ι') = x ∘ ι := Fin.cons_self_tail (x ∘ ι)
    cases hx : x (ι 0) <;> simp only [hx] at he ⊢ <;> simp [he]

lemma library (P : Bank n) (ι : Fin j → Fin n) (S : List (Input j → Bool)) :
    ∃ Q : Bank n, Grows P Q ∧ Q.size ≤ P.size+4*2^j*S.length ∧
      ∀ f ∈ S, Q.Ready (fun x => f (x ∘ ι)) := by
  induction S with
  | nil => exact ⟨P,Grows.refl _,by simp, by simp⟩
  | cons f S ih =>
    obtain ⟨A,hA,ha,hS⟩ := ih
    obtain ⟨Q,hQ,hq,hf⟩ := select A ι (fun a _ => f a) (fun a => constant _ _)
    refine ⟨Q,hA.trans hQ,by rw [List.length_cons, Nat.mul_succ]; omega, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact hf
    · exact (hS g h).extend hQ

lemma suffix_bank (a q : ℕ) :
    ∃ Q : Bank (a+q), Q.size ≤ 4*2^q*2^(2^q) ∧
      ∀ f : Input q → Bool, Q.Ready (fun x => f (x ∘ Fin.natAdd a)) := by
  obtain ⟨Q,_,hQ,h⟩ := library (empty (a+q)) (Fin.natAdd a)
    (Finset.univ : Finset (Input q → Bool)).toList
  refine ⟨Q,?_,fun f => h f (by simp)⟩
  simpa [empty,Input] using hQ

end Bank

lemma prefix_cost (a q : ℕ) (T : Input (a+q) → Bool) :
    ∃ s, ∃ C : Code (a+q) s, Legal C ∧ Standard C ∧ eval C = T ∧
      s+4 ≤ 4*2^q*2^(2^q)+4*2^a := by
  obtain ⟨A,hA,h⟩ := Bank.suffix_bank a q
  let F := fun (u : Input a) (x : Input (a+q)) => T (Fin.append u (x ∘ Fin.natAdd a))
  obtain ⟨B,_,hB,hf⟩ := A.select (Fin.castAdd q) F
    (fun u => h (fun v => T (Fin.append u v)))
  obtain ⟨C,hC,hs,he⟩ := Bank.output hf
  refine ⟨_,C,hC,hs,?_,by omega⟩
  rw [he]
  funext x
  exact congrArg T Fin.append_castAdd_natAdd

private lemma tag_choice (n : ℕ) (hn : 2 ≤ n) :
    ∃ q, q + 2^q + q ≤ n ∧ n+1 ≤ 4*2^q := by
  let q := n.log2 - 1
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr hn
  have he : n.log2 = q+1 := by unfold q; omega
  have h := Nat.log2_self_le (by omega : n ≠ 0)
  have h' := Nat.lt_log2_self (n:=n)
  rw [he,Nat.pow_succ] at h
  rw [he,Nat.pow_succ,Nat.pow_succ] at h'
  have hq (m : ℕ) : 2*m ≤ 2^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ]
      by_cases hm : m = 0
      · subst m; decide
      omega
  exact ⟨q,by have := hq q; omega,by omega⟩

/-- Deterministic exact endpoint of Theorem 8.4 in the gate syntax
of the lower bound, with AND, OR and NOT as the only operations. -/
theorem exact_boolean (n : ℕ) (T : Input n → Bool) :
    ∃ s, ∃ C : Code n s, Legal C ∧ Standard C ∧ eval C = T ∧
      max 1 s * (n+1) ≤ 32*2^n := by
  by_cases hn : 2 ≤ n
  · obtain ⟨q,hq,hm⟩ := tag_choice n hn
    obtain ⟨a,rfl⟩ : ∃ a, n = a+q := ⟨n-q,by omega⟩
    obtain ⟨s,C,hC,hS,hT,h⟩ := prefix_cost a q T
    have hh : 4*2^q*2^(2^q) ≤ 4*2^a := by
      rw [mul_assoc,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨s,C,hC,hS,hT,?_⟩
    apply le_trans (Nat.mul_le_mul (show max 1 s ≤ 8*2^a by omega) hm)
    rw [pow_add]
    exact le_of_eq (by ring)
  · obtain ⟨Q,_,hQ,hT⟩ := Bank.select (Bank.empty n) id (fun u _ => T u)
      (fun _ => Bank.constant _ _)
    obtain ⟨C,hC,hs,he⟩ := Bank.output hT
    change Q.size+4 = 0+4*2^n at hQ
    refine ⟨_,C,hC,hs,he,?_⟩
    apply le_trans (Nat.mul_le_mul_left _ (show n+1 ≤ 2 by omega))
    omega

theorem exact_least_cost (n : ℕ) (T : Input n → Bool) :
    leastCost T (1/2) * (n+1) ≤ 32*2^n := by
  obtain ⟨s,C,hC,_,hT,h⟩ := exact_boolean n T
  refine le_trans (Nat.mul_le_mul_right _ ((leastCost_spec T le_rfl).2 ?_)) h
  refine ⟨by omega,s,le_max_right _ _,C,hC,?_⟩
  rw [hT]
  have he : hits T T = 2^n := by simp [hits, Input]
  rw [he]
  push_cast
  linarith

/-- Two-sided bounds of the same order for each fixed positive advantage.
The exceptional set works for all advantages at once. -/
theorem fixed_advantage_window (n : ℕ) (hn : 2 ≤ n) :
    ∃ bad : Finset (Input n → Bool), bad.card * (n+1) ≤ 2^(2^n) ∧
      ∀ T ∉ bad, ∀ η : ℝ, 0 < η → η ≤ 1/2 →
        η^2 * 2^n ≤ 56*n*leastCost T η ∧ leastCost T η * (n+1) ≤ 32*2^n := by
  obtain ⟨bad,hb,h⟩ := fixed_advantage n hn
  refine ⟨bad,hb,fun T hT η hp he => ⟨h T hT η hp he,?_⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((leastCost_spec T he).2 ?_)) (exact_least_cost n T)
  obtain ⟨hs,j,hj,C,hC,ha⟩ := (leastCost_spec T (η:=1/2) le_rfl).1
  exact ⟨hs,j,hj,C,hC,le_trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) (by positivity)) ha⟩

end
end TensorLimits.BooleanPrediction
