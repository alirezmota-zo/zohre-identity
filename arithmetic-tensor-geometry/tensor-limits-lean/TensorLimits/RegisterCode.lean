import TensorLimits.Construction

/-! Static register equations for the division-free programs in Section 9.
All steps write distinct odd registers, so the final register file records
the intermediate gate values and their full lists of formal products. -/
namespace TensorLimits.Registers
open TensorLimits.Construction TensorLimits.Division TensorLimits.Records

def slot (j : Nat) := 2*j+1

def available (j i : Nat) := i % 2 = 0 ∨ i < slot j

def flow (p : List Step) (j : Nat) (t : Step) :=
  available j t.left ∧ available j t.right ∧ t.op ≠ .div ∧
  (∀ v, run p v (slot j) = t.op.eval (run p v t.left) (run p v t.right)) ∧
  ∀ v, expandReg p v (slot j) = expandOp t.op (expandReg p v t.left) (expandReg p v t.right)

variable {p : List Step} {i j k : Nat} {o : Op}

theorem available.ne {v : Nat} (h : available j i) (hj : j ≤ v) : i ≠ slot v := by
  unfold available slot at h
  unfold slot
  omega

theorem keep_run (v : Reg Rat) (p : List Step) (o : Op) (a b j : Nat)
    (hne : j ≠ slot p.length) :
    run (p ++ [⟨o,dest p,a,b⟩]) v j = run p v j := by
  rw [run_sn]
  exact if_neg hne

theorem keep_exp (v : Reg Rat) (p : List Step) (o : Op) (a b j : Nat)
    (hne : j ≠ slot p.length) :
    expandReg (p ++ [⟨o,dest p,a,b⟩]) v j = expandReg p v j := by
  unfold expandReg
  rw [formal_sn]
  exact if_neg hne

theorem flow_all (hc : Code p) (j : Nat) (hj : j < p.length) :
    flow p j p[j] := by
  induction hc generalizing j with
  | nil => simp at hj
  | @append p a b o _ ha hb ho ih =>
    by_cases hl : j < p.length
    · rw [List.getElem_append_left hl]
      obtain ⟨hl',hr',ho',hu,ht⟩ := ih j hl
      have hn : slot j ≠ slot p.length := by unfold slot; omega
      refine ⟨hl',hr',ho',?_,?_⟩
      · intro v
        rw [keep_run _ _ _ _ _ _ hn,keep_run _ _ _ _ _ _ (hl'.ne (Nat.le_of_lt hl)),
          keep_run _ _ _ _ _ _ (hr'.ne (Nat.le_of_lt hl))]
        exact hu v
      · intro v
        rw [keep_exp _ _ _ _ _ _ hn,keep_exp _ _ _ _ _ _ (hl'.ne (Nat.le_of_lt hl)),
          keep_exp _ _ _ _ _ _ (hr'.ne (Nat.le_of_lt hl))]
        exact ht v
    · have he : j = p.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero]
      change available p.length a at ha
      change available p.length b at hb
      refine ⟨ha,hb,ho,?_,?_⟩
      · intro v
        rw [keep_run _ _ _ _ _ _ (ha.ne (Nat.le_refl _)),
          keep_run _ _ _ _ _ _ (hb.ne (Nat.le_refl _)),run_sn]
        change put _ (slot p.length) _ (slot p.length) = _
        simp [put]
      · intro v
        rw [keep_exp _ _ _ _ _ _ (ha.ne (Nat.le_refl _)),
          keep_exp _ _ _ _ _ _ (hb.ne (Nat.le_refl _))]
        unfold expandReg
        rw [formal_sn]
        change put _ (slot p.length) _ (slot p.length) = _
        simp [put]

theorem input_exp (hc : Code p) (v : Reg Rat) (hi : i % 2 = 0) :
    expandReg p v i = [v i] := by
  induction hc with
  | nil => rfl
  | append _ _ _ _ ih =>
    rw [keep_exp _ _ _ _ _ _ (by unfold slot; omega)]
    exact ih


def finish (p : List Step) (i : Nat) := p ++ [⟨.add,dest p,i,8⟩]

theorem finish_code (hc : Code p) (hi : free p i) : Code (finish p i) :=
  Code.append hc hi (.inl rfl) (by intro h; cases h)

theorem finish_run (hc : Code p) (i : Nat) (B : Bank) (x : Nat) :
    run (finish p i) (init B x) (slot ((finish p i).length-1)) = run p (init B x) i := by
  unfold finish
  rw [run_sn]
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,Step.apply,Op.eval]
  change put _ (slot p.length) _ (slot p.length) = _
  simp [put,(source p hc 8 rfl).1 B x,init,Rat.add_zero]

theorem finish_bound (hc : Code p) (B : Bank) (d : Nat)
    (h : ∀ t ∈ expandReg p (unmasked B) i, ∀ j, Valuation t j → -(d : Int) ≤ j) :
    ∀ t ∈ expandReg (finish p i) (unmasked B) (slot ((finish p i).length-1)),
      ∀ j, Valuation t j → -(d : Int) ≤ j := by
  intro t ht j hj
  unfold finish at ht
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at ht
  have he : expandReg (p ++ [⟨.add,dest p,i,8⟩]) (unmasked B) (slot p.length) =
      expandReg p (unmasked B) i ++ expandReg p (unmasked B) 8 := by
    unfold expandReg
    rw [formal_sn]
    change put _ (slot p.length) _ (slot p.length) = _
    simp [put,expandOp]
  rw [he,input_exp hc _ (by decide : 8 % 2 = 0)] at ht
  rcases List.mem_append.mp ht with ht|ht
  · exact h t ht j hj
  · obtain rfl := List.mem_singleton.mp ht
    exact (hj.nz rfl).elim

theorem upper_program (n d : Nat) (hn : 2 ≤ n) (T : Nat → Bool) :
    ∃ (B : Bank) (p : List Step), B.a + B.b = n ∧ Code p ∧ 0 < p.length ∧
      p.length * Seeds.tradeoff n d ≤ 121 * 2^n ∧
      (∀ t ∈ expandReg p (unmasked B) (slot (p.length-1)), ∀ j,
        Valuation t j → -(d : Int) ≤ j) ∧
      ∀ x, x < 2^n → ∃ z : Int,
        run p (init B x) (slot (p.length-1)) = (z : Rat) ∧ z % 2 = Seeds.bit (T x) := by
  obtain ⟨B,p,i,ha,hp,hi,hc,hd,ho⟩ := theorem_9_5_expanded n d hn T
  refine ⟨B,finish p i,ha,finish_code hp hi,by simp [finish],?_,finish_bound hp _ _ hd,?_⟩
  · simp only [finish,List.length_append,List.length_singleton,Nat.succ_mul]
    have h : Seeds.tradeoff n d ≤ 2^n :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · intro x hx
    rw [finish_run hp i]
    exact ho x hx

end TensorLimits.Registers
