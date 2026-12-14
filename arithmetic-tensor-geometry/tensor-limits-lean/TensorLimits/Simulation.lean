import TensorLimits.Division

/-! The Boolean-to-arithmetic simulation and averaging step of Proposition 8.1.
The machine-to-circuit conversion is an external input. -/
namespace TensorLimits.Simulation
open TensorLimits.Division

inductive Gate where
  | conj (out a b : Nat)
  | neg (out a : Nat)
  | disj (out a b : Nat)

def step : Gate → Reg Bool → Reg Bool
  | .conj i a b, v => put v i (v a && v b)
  | .neg i a, v => put v i (!v a)
  | .disj i a b, v => put v i (v a || v b)

def execute : List Gate → Reg Bool → Reg Bool
  | [], v => v
  | g::gs, v => execute gs (step g v)

def bit (b : Bool) : Rat := if b then 1 else 0

/-- The first two registers are temporary. Register 2 stores the constant one. -/
def Rel (v : Reg Bool) (w : Reg Rat) := w 2 = 1 ∧ ∀ i, w (i+3) = bit (v i)

def liftInput (v : Reg Bool) : Reg Rat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | i+3 => bit (v i)

def block : Gate → List Step
  | .conj i a b => [⟨.mul,i+3,a+3,b+3⟩]
  | .neg i a => [⟨.sub,i+3,2,a+3⟩]
  | .disj i a b => [⟨.add,0,a+3,b+3⟩, ⟨.mul,1,a+3,b+3⟩, ⟨.sub,i+3,0,1⟩]

def compile : List Gate → List Step
  | [] => []
  | g::gs => block g ++ compile gs

theorem bit_and (x y : Bool) : bit (x && y) = bit x * bit y := by cases x <;> cases y <;> grind [bit]
theorem bit_not (x : Bool) : bit (!x) = 1 - bit x := by cases x <;> grind [bit]
theorem bit_or (x y : Bool) : bit (x || y) = bit x + bit y - bit x * bit y := by
  cases x <;> cases y <;> grind [bit]

theorem step_sim (g : Gate) {v : Reg Bool} {w : Reg Rat} (h : Rel v w) :
    Rel (step g v) (run (block g) w) := by
  obtain ⟨h2,h⟩ := h
  constructor
  · cases g <;> simp [block,run,Step.apply,put,h2]
  · intro i
    cases g <;> simp [block,run,Step.apply,put,Op.eval,h2,h,step] <;>
      split <;> simp_all [bit_and,bit_not,bit_or]

theorem simulation (gs : List Gate) {v : Reg Bool} {w : Reg Rat} (h : Rel v w) :
    Legal (compile gs) w ∧ Rel (execute gs v) (run (compile gs) w) := by
  induction gs generalizing v w with
  | nil => exact ⟨trivial,h⟩
  | cons g gs ih =>
    have hs := ih (step_sim g h)
    cases g <;> simpa [compile, block, execute, run, Legal] using hs

theorem length_bound (gs : List Gate) : (compile gs).length ≤ 3*gs.length := by
  induction gs with
  | nil => simp [compile]
  | cons g gs ih =>
    have hl : (block g).length ≤ 3 := by cases g <;> simp [block]
    simp only [compile,List.length_append,List.length_cons]
    omega

theorem exact_output (gs : List Gate) (v : Reg Bool) (out : Nat) :
    Legal (compile gs) (liftInput v) ∧
    run (compile gs) (liftInput v) (out+3) = bit (execute gs v out) := by
  have hs := simulation gs (v:=v) (w:=liftInput v) ⟨rfl,fun _ => rfl⟩
  exact ⟨hs.1,hs.2.2 out⟩

theorem exists_tape {C : Type} (cs : List C) (hcs : cs ≠ []) (score : C → Nat)
    (target : Nat) (h : cs.length * target ≤ (cs.map score).sum) :
    ∃ c ∈ cs, target ≤ score c := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons] at h
    by_cases he : target ≤ score c
    · exact ⟨c,by simp,he⟩
    by_cases hn : cs = []
    · subst cs; simp at h; omega
    obtain ⟨d,hd,ht⟩ := ih hn (by omega)
    exact ⟨d,List.mem_cons_of_mem _ hd,ht⟩

def hits {X : Type} (xs : List X) (t : X → Bool) (p : X → Rat) :=
  (xs.filter (fun x => p x == bit (t x))).length

/-- After averaging over the coin tape one arithmetic program predicts
at least target bits correctly. Its output is an exact bit everywhere. -/
theorem fixed_predictor {X C : Type} (gs : List Gate) (v : C → X → Reg Bool)
    (out target : Nat) (xs : List X) (truth : X → Bool) (cs : List C) (hne : cs ≠ [])
    (h : cs.length * target ≤
      (cs.map (fun c => hits xs truth (fun x => bit (execute gs (v c x) out)))).sum) :
    ∃ (c : C) (p : List Step), c ∈ cs ∧ p.length ≤ 3 * gs.length ∧
      (∀ x, Legal p (liftInput (v c x)) ∧
        run p (liftInput (v c x)) (out+3) = bit (execute gs (v c x) out)) ∧
      target ≤ hits xs truth (fun x => run p (liftInput (v c x)) (out+3)) := by
  obtain ⟨c,hc,ht⟩ := exists_tape cs hne _ target h
  refine ⟨c,compile gs,hc,length_bound gs,fun x => exact_output _ _ _,?_⟩
  have e : (fun x => run (compile gs) (liftInput (v c x)) (out+3)) =
      fun x => bit (execute gs (v c x) out) := funext (fun _ => (exact_output _ _ _).2)
  rw [e]
  exact ht
end TensorLimits.Simulation
