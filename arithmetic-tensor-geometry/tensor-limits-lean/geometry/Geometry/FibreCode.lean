import Geometry.BooleanUpper

/-! # Boolean circuits for predictions on fibres

Each address selects either a constant bit or a signed coordinate of
the suffix. The constant case uses the compressed exact circuit.
-/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
noncomputable section

def «prefix» {d j : ℕ} (x : Input (d+j)) : Input d := x ∘ Fin.castAdd j
def suffix {d j : ℕ} (x : Input (d+j)) : Input j := x ∘ Fin.natAdd d
def literal {j : ℕ} (l : Fin j × Bool) (y : Input j) :=
  if l.2 then !(y l.1) else y l.1

def fibreEquiv (d j : ℕ) : Input (d+j) ≃ Input d × Input j where
  toFun x := («prefix» x, suffix x)
  invFun y := Fin.append y.1 y.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv y := by ext <;> simp [«prefix», suffix]

variable {d j s : ℕ}

private def includeWire (j : ℕ) : Wire d s → Wire (d+j) s
  | .inl (.inl i) => .inl (.inl (i.castAdd j))
  | .inl (.inr i) => .inl (.inr i)
  | .inr b => .inr b

private lemma include_read (x : Input (d+j)) (y : Fin s → Bool) (w : Wire d s) :
    read x y (includeWire j w) = read («prefix» x) y w := by
  rcases w with (i|i)|b <;> rfl

private def includeCode (j : ℕ) (C : Code d s) : Code (d+j) s :=
  (fun i => ((C.1 i).1, fun b => includeWire j ((C.1 i).2 b)), includeWire j C.2)

private lemma include_legal (j : ℕ) {C : Code d s} (h : Legal C) :
    Legal (includeCode j C) := by
  intro i b k hk
  change includeWire j ((C.1 i).2 b) = _ at hk
  apply h i b
  rcases he : (C.1 i).2 b with (a|a)|e <;> simp [he,includeWire] at hk ⊢
  exact hk

private lemma include_eval (j : ℕ) {C : Code d s} (h : Legal C) (x : Input (d+j)) :
    eval (includeCode j C) x = eval C («prefix» x) := by
  have he : stage (includeCode j C) x s = stage C («prefix» x) s := by
    apply (equations C h _ _).mp
    intro i
    have h' := (equations _ (include_legal j h) x _).mpr rfl i
    simpa only [step,includeCode,include_read] using h'
  rw [eval, he]
  exact include_read x _ C.2

theorem prefix_code (d j : ℕ) (f : Input d → Bool) :
    ∃ s, max 1 s * (d+1) ≤ 32*2^d ∧
      ∃ C : Code (d+j) s, Legal C ∧ Standard C ∧ eval C = fun x => f («prefix» x) := by
  obtain ⟨s,C,hC,hS,hF,h⟩ := exact_boolean d f
  exact ⟨s,h,includeCode j C,include_legal j hC,hS,funext fun x =>
    (include_eval j hC x).trans (congrFun hF _)⟩

private lemma signed_leaves (d j : ℕ) (f : Input d → Fin j × Bool) (l : List (Input d)) :
    ∃ P : Bank (d+j), P.size ≤ l.length ∧
      ∀ u ∈ l, P.Ready (fun x => literal (f u) (suffix x)) := by
  induction l with
  | nil => exact ⟨Bank.empty _,le_rfl,by simp⟩
  | cons u l ih =>
    obtain ⟨P,hP,h⟩ := ih
    have hv := P.input (Fin.natAdd d (f u).1)
    obtain ⟨Q,hQ,hq,hn⟩ := Bank.gate _ (Or.inr (Or.inr rfl)) hv hv
    refine ⟨Q,by rw [List.length_cons]; omega,?_⟩
    intro v hv'
    rcases List.mem_cons.mp hv' with rfl | he
    · unfold literal
      by_cases hh : (f v).2 = true
      · simp only [if_pos hh]
        exact hn
      · simp only [if_neg hh]
        exact hv.extend hQ
    · exact (h v he).extend hQ

theorem literal_code (d j : ℕ) (f : Input d → Fin j × Bool) :
    ∃ s, max 1 s ≤ 8*2^d ∧ ∃ C : Code (d+j) s,
      Legal C ∧ Standard C ∧ eval C = fun x => literal (f («prefix» x)) (suffix x) := by
  obtain ⟨P,hp,h⟩ := signed_leaves d j f Finset.univ.toList
  have hp' : P.size ≤ 2^d := by simpa [Input] using hp
  obtain ⟨Q,_,hq,hf⟩ := P.select (Fin.castAdd j) (fun u x => literal (f u) (suffix x))
    (fun u => h u (by simp))
  exact ⟨Q.size,by omega,Bank.output hf⟩

end
end TensorLimits.BooleanPrediction
