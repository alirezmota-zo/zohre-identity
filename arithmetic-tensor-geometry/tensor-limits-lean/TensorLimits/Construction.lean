import TensorLimits.Seeds
import TensorLimits.Simulation
import TensorLimits.Expansion

/-! Register implementations of the two all-table constructions in Theorem 9.5.
Even registers contain constants or individual Boolean inputs. Odd registers
receive gate results in topological order. A path list enumerates denominator
exponents before like terms are combined. -/
namespace TensorLimits.Construction

open TensorLimits.Seeds TensorLimits.Division

structure Bank where
  a : Nat
  b : Nat
  data : Nat → Int

def row (B : Bank) (x : Nat) := x / 2^B.b
def col (B : Bank) (x : Nat) := x % 2^B.b
def digit (k i : Nat) : Int := ((k / 2^i % 2 : Nat) : Int)

def init (B : Bank) (x j : Nat) : Rat :=
  if j = 0 then 2⁻¹ else
  if j % 8 = 2 then (B.data (j/8) : Rat) else
  if j % 8 = 4 ∧ j/8 < B.a then (digit (row B x) (j/8) : Rat) else
  if j % 8 = 6 ∧ j/8 < B.b then (digit (col B x) (j/8) : Rat) else 0

def combine : Op → List Nat → List Nat → List Nat
  | .mul, l, r => l.flatMap (fun i => r.map (fun j => i+j))
  | _, l, r => l ++ r

def paths : List Step → Reg (List Nat) → Reg (List Nat)
  | [], v => v
  | s::ss, v => paths ss (put v s.dst (combine s.op (v s.left) (v s.right)))

def base (j : Nat) := if j = 0 then [(1 : Nat)] else [0]

def dest (p : List Step) := 2*p.length+1
def free (p : List Step) (j : Nat) := j % 2 = 0 ∨ j < dest p

inductive Code : List Step → Prop where
  | nil : Code []
  | append {p : List Step} {i j : Nat} {op : Op} (h : Code p)
    (hi : free p i) (hj : free p j) (ho : op ≠ .div) :
    Code (p ++ [⟨op,dest p,i,j⟩])

def Ready (B : Bank) (p : List Step) (d : Nat) (f : Nat → Int) :=
  ∃ i, free p i ∧ (∀ x, x < 2^(B.a+B.b) → run p (init B x) i = (f x : Rat)) ∧
    ∀ k ∈ paths p base i, k ≤ d

def Ext (p q : List Step) (n : Nat) :=
  Code q ∧ q.length = p.length + n ∧
    ∀ B d f, Ready B p d f → Ready B q d f

variable {p q r : List Step} {B : Bank} {d e n m : Nat} {f g : Nat → Int}

theorem Ext.trans (h : Ext p q n) (h' : Ext q r m) : Ext p r (n+m) :=
  ⟨h'.1,by rw [h'.2.1,h.2.1,Nat.add_assoc],fun B d f hf => h'.2.2 _ _ _ (h.2.2 B d f hf)⟩

theorem Ext.refl (h : Code p) : Ext p p 0 := ⟨h,rfl,fun _ _ _ h => h⟩

theorem Ext.lift (h : Ext p q n) (hf : Ready B p d f) : Ready B q d f := h.2.2 _ _ _ hf

theorem Ready.mono (h : Ready B p d f) (he : d ≤ e) : Ready B p e f := by
  obtain ⟨i,hi,hf,hg⟩ := h
  exact ⟨i,hi,hf,fun k hk => Nat.le_trans (hg k hk) he⟩

theorem Ready.change (h : Ready B p d f)
    (he : ∀ x, x < 2^(B.a+B.b) → f x = g x) : Ready B p d g := by
  obtain ⟨i,hi,hf,hg⟩ := h
  exact ⟨i,hi,fun x hx => by rw [hf x hx,he x hx],hg⟩

theorem run_sn (p : List Step) (s : Step) (v : Reg Rat) :
    run (p++[s]) v = s.apply (run p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih => exact ih _

theorem path_sn (p : List Step) (s : Step) (v : Reg (List Nat)) :
    paths (p++[s]) v = put (paths p v) s.dst
      (combine s.op (paths p v s.left) (paths p v s.right)) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih => exact ih _

theorem append {i j : Nat} {op : Op} (h : Code p) (hi : free p i) (hj : free p j)
    (ho : op ≠ .div) : Ext p (p ++ [⟨op,dest p,i,j⟩]) 1 := by
  refine ⟨Code.append h hi hj ho,by simp,?_⟩
  rintro B d f ⟨k,hk,hf,hg⟩
  have hn : k ≠ dest p := by unfold free dest at hk; unfold dest; omega
  refine ⟨k,?_,?_,?_⟩
  · simp only [free,dest,List.length_append,List.length_cons,List.length_nil] at *
    omega
  · intro x hx
    rw [run_sn]
    simpa only [Step.apply,put,if_neg hn] using hf x hx
  · rw [path_sn]
    simpa only [put,if_neg hn] using hg

def act : Op → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def depth (o : Op) (d e : Nat) := match o with
  | .mul => d+e
  | _ => max d e

theorem gate (h : Code p) (hf : Ready B p d f) (hg : Ready B p e g)
    (o : Op) (ho : o ≠ .div) :
    ∃ q, Ext p q 1 ∧ Ready B q (depth o d e) (fun x => act o (f x) (g x)) := by
  obtain ⟨i,hi,hi',hu⟩ := hf
  obtain ⟨j,hj,hj',hv⟩ := hg
  refine ⟨_,append h hi hj ho,dest p,.inr ?_,?_,?_⟩
  · simp only [dest,List.length_append,List.length_cons,List.length_nil]; omega
  · intro x hx
    rw [run_sn]
    simp only [Step.apply,put,ite_true,hi' x hx,hj' x hx]
    cases o <;> first | exact (ho rfl).elim | simp [act,Op.eval]
  · rw [path_sn]
    simp only [put,ite_true]
    intro k hk
    cases o with
    | mul =>
      obtain ⟨a,ha,hmem⟩ := List.mem_flatMap.mp hk
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hmem
      exact Nat.add_le_add (hu a ha) (hv b hb)
    | add | sub | div =>
      rcases List.mem_append.mp hk with h' | h'
      · exact Nat.le_trans (hu k h') (Nat.le_max_left _ _)
      · exact Nat.le_trans (hv k h') (Nat.le_max_right _ _)


theorem source (p : List Step) (h : Code p) (i : Nat) (hi : i % 2 = 0) :
    (∀ B x, run p (init B x) i = init B x i) ∧ paths p base i = base i := by
  induction h with
  | nil => exact ⟨fun _ _ => rfl,rfl⟩
  | @append p j k o _ _ _ _ ih =>
    have hn : i ≠ dest p := by unfold dest; omega
    constructor
    · intro B x
      rw [run_sn]
      simpa only [Step.apply,put,if_neg hn] using ih.1 B x
    · rw [path_sn]
      simpa only [put,if_neg hn] using ih.2

theorem input (h : Code p) (i : Nat) (hi : i % 2 = 0) (hn : i ≠ 0)
    (he : ∀ x, init B x i = (f x : Rat)) : Ready B p 0 f := by
  have hs := source p h i hi
  refine ⟨i,.inl hi,fun x _ => (hs.1 B x).trans (he x),?_⟩
  simp [hs.2,base,hn]

theorem lit (h : Code p) (B : Bank) (i : Nat) :
    Ready B p 0 (fun _ => B.data i) := by
  apply input h (8*i+2) (by omega) (by omega)
  intro x
  simp [init,show (8*i+2)%8 = 2 by omega,show (8*i+2)/8 = i by omega]

theorem rowbit (h : Code p) (i : Nat) (hi : i < B.a) :
    Ready B p 0 (fun x => digit (row B x) i) := by
  apply input h (8*i+4) (by omega) (by omega)
  intro x
  simp [init,show (8*i+4)%8 = 4 by omega,show (8*i+4)/8 = i by omega,hi]

theorem colbit (h : Code p) (i : Nat) (hi : i < B.b) :
    Ready B p 0 (fun x => digit (col B x) i) := by
  apply input h (8*i+6) (by omega) (by omega)
  intro x
  simp [init,show (8*i+6)%8 = 6 by omega,show (8*i+6)/8 = i by omega,hi]

theorem mux (h : Code p) (hf : Ready B p d f) (hg : Ready B p d g)
    {b : Nat → Int} (hb : Ready B p 0 b) :
    ∃ q, Ext p q 3 ∧ Ready B q d (fun x => f x + b x * (g x - f x)) := by
  obtain ⟨q,hq,hd⟩ := gate h hg hf .sub (by intro h; cases h)
  change Ready B q (max d d) _ at hd
  rw [Nat.max_self] at hd
  obtain ⟨r,hr,ht⟩ := gate hq.1 (hq.lift hb) hd .mul (by intro h; cases h)
  change Ready B r (0 + d) _ at ht
  rw [Nat.zero_add] at ht
  obtain ⟨s,hs,hu⟩ := gate hr.1 (hr.lift (hq.lift hf)) ht .add (by intro h; cases h)
  change Ready B s (max d d) _ at hu
  rw [Nat.max_self] at hu
  exact ⟨s,(hq.trans hr).trans hs,hu⟩


theorem selector (h : Code p) (a : Nat → Nat → Int) (k : Nat → Nat) (n : Nat)
    (ha : ∀ i, i < 2^n → Ready B p d (fun x => a x i))
    (hk : ∀ i, i < n → Ready B p 0 (fun x => digit (k x) i)) :
    ∃ q, Ext p q (selectorGates n) ∧ Ready B q d (fun x => select n (a x) (k x)) := by
  induction n generalizing a k p with
  | zero => exact ⟨p,Ext.refl h,ha 0 (by decide)⟩
  | succ n ih =>
    have hk' (i : Nat) (hi : i < n) : Ready B p 0 (fun x => digit (k x / 2) i) := by
      apply Ready.change (hk (i+1) (by omega))
      intro x _
      unfold digit
      rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 2]
    obtain ⟨q,hq,hx⟩ := ih h (fun x i => a x (2*i)) (fun x => k x / 2)
      (fun i hi => ha _ (by rw [Nat.pow_succ]; omega)) hk'
    obtain ⟨r,hr,hy⟩ := ih hq.1 (fun x i => a x (2*i+1)) (fun x => k x / 2)
      (fun i hi => hq.lift (ha _ (by rw [Nat.pow_succ]; omega))) (fun i hi => hq.lift (hk' i hi))
    obtain ⟨s,hs,hz⟩ := mux hr.1 (hr.lift hx) hy (hr.lift (hq.lift (hk 0 (by omega))))
    refine ⟨s,(hq.trans hr).trans hs,Ready.change hz ?_⟩
    intro x _
    simp [digit,select]

theorem halve (h : Code p) (hf : Ready B p d f) (he : ∀ x, x < 2^(B.a+B.b) → f x = 2*g x) :
    ∃ q, Ext p q 1 ∧ Ready B q (d+1) g := by
  obtain ⟨i,hi,hi',hu⟩ := hf
  have hs := source p h 0 rfl
  refine ⟨_,append h hi (j:=0) (.inl rfl) (op:=.mul) (by intro h; cases h),
    dest p,.inr ?_,?_,?_⟩
  · simp only [dest,List.length_append,List.length_cons,List.length_nil]; omega
  · intro x hx
    rw [run_sn]
    simp only [Step.apply,put,ite_true,Op.eval,hi' x hx,he x hx,hs.1,Rat.intCast_mul,
      Rat.intCast_ofNat]
    change 2 * (g x : Rat) * (2 : Rat)⁻¹ = _
    rw [Rat.mul_comm 2,Rat.mul_assoc,Rat.mul_inv_cancel _ (by decide), Rat.mul_one]
  · rw [path_sn]
    simp only [put,ite_true,combine,hs.2]
    intro k hk
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hk
    simp [base] at hb
    have := hu a ha
    omega

theorem iterates (h : Code p) (hf : Ready B p 0 f) (n : Nat)
    (he : ∀ x, x < 2^(B.a+B.b) → ∀ i, i < n →
      trace 2 (f x) i * (trace 2 (f x) i - 1) = 2 * trace 2 (f x) (i+1)) :
    ∃ q, Ext p q (3*n) ∧ ∀ i, i ≤ n → Ready B q (height i) (fun x => trace 2 (f x) i) := by
  induction n with
  | zero =>
    refine ⟨p,Ext.refl h,?_⟩
    intro i hi
    rw [show i = 0 by omega]
    exact hf
  | succ n ih =>
    obtain ⟨q,hq,hT⟩ := ih (fun x hx i hi => he x hx i (by omega))
    have ht := hT n (by omega)
    obtain ⟨r,hr,hs⟩ := gate hq.1 ht ht .mul (by intro h; cases h)
    obtain ⟨s,hs',hu⟩ := gate hr.1 hs (hr.lift ht) .sub (by intro h; cases h)
    change Ready B s (max (height n + height n) (height n)) _ at hu
    rw [Nat.max_eq_left (by omega : height n ≤ height n + height n)] at hu
    obtain ⟨t,ht',hv⟩ := halve hs'.1 hu (g:=fun x => trace 2 (f x) (n+1)) (by
      intro x hx
      simp only [act]
      have := he x hx n (by omega)
      grind)
    refine ⟨t,?_,?_⟩
    · rw [Nat.mul_succ,show 3*n+3=3*n+1+1+1 by omega]
      exact ((hq.trans hr).trans hs').trans ht'
    · intro i hi
      by_cases h' : i ≤ n
      · exact ht'.lift (hs'.lift (hr.lift (hT i h')))
      · rw [show i=n+1 by omega,height_succ]
        exact hv


def libBank (a b : Nat) : Bank := ⟨a,b,fun i => (i : Int)⟩

theorem rows (a b m : Nat) :
    ∃ p, Ext [] p (m * selectorGates b) ∧
      ∀ i, i < m → Ready (libBank a b) p 0 (fun x => library b i (x % 2^b)) := by
  induction m with
  | zero => exact ⟨[],by rw [Nat.zero_mul]; exact Ext.refl Code.nil,fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨p,hp,hr⟩ := ih
    obtain ⟨q,hq,hs⟩ := selector hp.1 (B:=libBank a b) (d:=0)
      (fun _ j => trace 2 (m : Int) j % 2) (col (libBank a b)) b
      (fun j _ => by
        apply Ready.change (lit hp.1 (libBank a b) (trace 2 (m : Int) j % 2).toNat)
        intro x _
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)))
      (fun i hi => colbit hp.1 i hi)
    refine ⟨q,by rw [Nat.succ_mul]; exact hp.trans hq,?_⟩
    intro i hi
    by_cases h : i < m
    · exact hq.lift (hr i h)
    · rw [show i=m by omega]
      exact hs

theorem shared_program (a b : Nat) (wire : Nat → Nat) (hw : ∀ i, wire i < 2^(2^b : Nat)) :
    ∃ p, Code p ∧ p.length = sharedGates a b ∧
      Ready (libBank a b) p 0 (sharedOutput a b wire) := by
  obtain ⟨p,hp,hr⟩ := rows a b (2^(2^b : Nat))
  obtain ⟨q,hq,hs⟩ := selector hp.1
    (fun x i => library b (wire i) (x % 2^b)) (row (libBank a b)) a
    (fun i _ => hr _ (hw i)) (fun i hi => rowbit hp.1 i hi)
  exact ⟨q,hq.1,by rw [hq.2.1,hp.2.1,List.length_nil,Nat.zero_add]; rfl,hs⟩

theorem seed_program (a b : Nat) (data : Nat → Int)
    (he : ∀ x, x < 2^(a+b) → ∀ j, j+1 < 2^b →
      let t := binaryInput a b data x
      trace 2 t j * (trace 2 t j - 1) = 2 * trace 2 t (j+1))
    (hd : ∀ j, j < 2^b → ∀ t : Tree j, t.den ≤ d) :
    ∃ p, Code p ∧ p.length = gateCount a b ∧
      Ready ⟨a,b,data⟩ p d (binaryOutput 2 a b data) := by
  let S : Bank := ⟨a,b,data⟩
  obtain ⟨p,hp,hr⟩ := selector Code.nil (fun _ => data) (row S) a
    (fun i _ => lit Code.nil S i) (fun i hi => rowbit Code.nil i hi)
  change Ready S p 0 (binaryInput a b data) at hr
  obtain ⟨q,hq,ht⟩ := iterates hp.1 hr (2^b-1) (fun x hx j hj => he x hx j (by omega))
  have hT (i : Nat) (hi : i < 2^b) :
      Ready S q d (fun x => trace 2 (binaryInput a b data x) i) := by
    have h := hd i hi (full i)
    rw [full_den] at h
    exact (ht i (by omega)).mono h
  obtain ⟨s,hs,hb⟩ := selector hq.1
    (fun x => trace 2 (binaryInput a b data x)) (col S) b hT
    (fun i hi => colbit hq.1 i hi)
  exact ⟨s,hs.1,by rw [hs.2.1,hq.2.1,hp.2.1,List.length_nil,Nat.zero_add]; rfl,hb⟩

/-- For every table the compiled program is independent of the input.
It uses only binary additions, subtractions and multiplications. The register
values are rationals, with integrality required solely of the final result.
The path test bounds every expanded term, including zero terms. -/
theorem theorem_9_5_upper (n d : Nat) (hn : 2 ≤ n) (T : Nat → Bool) :
    ∃ (B : Bank) (p : List Step) (i : Nat),
      B.a + B.b = n ∧ Code p ∧ free p i ∧
      p.length * tradeoff n d ≤ 120 * 2^n ∧
      (∀ k ∈ paths p base i, k ≤ d) ∧
      ∀ x, x < 2^n → ∃ z : Int, run p (init B x) i = (z : Rat) ∧ z % 2 = bit (T x) := by
  obtain ⟨a,b,hab,h⟩ := parity_gate_upper n d hn
  rcases h with ⟨hcost,h⟩ | ⟨hcost,hd,h⟩
  · obtain ⟨w,hw,he⟩ := h T
    obtain ⟨p,hp,hl,i,hi,hv,hk⟩ := shared_program a b w hw
    refine ⟨libBank a b,p,i,hab,hp,hi,hl ▸ hcost,fun k h => Nat.le_trans (hk k h) (Nat.zero_le _),?_⟩
    intro x hx
    refine ⟨sharedOutput a b w x,hv x (by change x < 2^(a+b); rwa [hab]),?_⟩
    rw [he x hx]
    cases T x <;> decide
  · obtain ⟨data,_,he⟩ := h T
    obtain ⟨p,hp,hl,i,hi,hv,hk⟩ := seed_program a b data
      (fun x hx => (he x (by rwa [← hab])).2) hd
    refine ⟨⟨a,b,data⟩,p,i,hab,hp,hi,?_,hk,?_⟩
    · rw [hl]; omega
    intro x hx
    exact ⟨_,hv x (by change x < 2^(a+b); rwa [hab]),(he x hx).1⟩


open TensorLimits.Depth TensorLimits.Records

/-- The formal expansion at each register. This list retains multiplicity,
even for two references to the same child. Subtraction changes signs and
does not cancel repeated terms. -/
def expandOp : Op → List Rat → List Rat → List Rat
  | .add, l, r => l ++ r
  | .sub, l, r => l ++ r.map (fun t => -t)
  | .mul, l, r => l.flatMap (fun a => r.map (fun b => a*b))
  | .div, _, _ => []

def formal : List Step → Reg (List Rat) → Reg (List Rat)
  | [], v => v
  | s::ss, v => formal ss (put v s.dst (expandOp s.op (v s.left) (v s.right)))

def expandReg (p : List Step) (u : Reg Rat) : Reg (List Rat) :=
  formal p (fun j => [u j])

theorem formal_sn (p : List Step) (s : Step) (v : Reg (List Rat)) :
    formal (p++[s]) v = put (formal p v) s.dst
      (expandOp s.op (formal p v s.left) (formal p v s.right)) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih => exact ih _

theorem op_sum (o : Op) (h : o ≠ .div) (l r : List Rat) :
    sum id (expandOp o l r) = o.eval (sum id l) (sum id r) := by
  cases o with
  | add => exact sum_append _ _ _
  | mul => exact sum_cartesian id id l r (fun a b => a*b) id (fun _ _ => rfl)
  | sub =>
    have hn : sum id (r.map (fun t => -t)) = -sum id r := by
      induction r with
      | nil => simp only [List.map_nil,sum]; grind
      | cons a r ih => rw [List.map_cons,sum,ih,sum]; grind
    rw [expandOp,sum_append,hn,Op.eval]; exact (Rat.sub_eq_add_neg _ _).symm
  | div => exact (h rfl).elim

theorem expansion_exact (h : Code p) (u : Reg Rat) (i : Nat) :
    sum id (expandReg p u i) = run p u i := by
  induction h generalizing i with
  | nil => simp [expandReg,formal,run,sum,Rat.add_zero]
  | @append p j k op _ _ _ ho ih =>
    unfold expandReg at *
    rw [formal_sn,run_sn]
    simp only [Step.apply,put]
    by_cases hi : i = dest p
    · rw [if_pos hi,if_pos hi,op_sum op ho,ih,ih]
    · rw [if_neg hi,if_neg hi,ih]

def Covers (l : List Rat) (ds : List Nat) :=
  ∀ t ∈ l, ∃ j ∈ ds, Local ((2 : Rat)^j * t)

theorem covers_op (o : Op) {l r : List Rat} {a b : List Nat}
    (hl : Covers l a) (hr : Covers r b) :
    Covers (expandOp o l r) (combine o a b) := by
  intro t ht
  cases o with
  | add =>
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨j,hj,he⟩ := hl t h
      exact ⟨j,List.mem_append_left _ hj,he⟩
    · obtain ⟨j,hj,he⟩ := hr t h
      exact ⟨j,List.mem_append_right _ hj,he⟩
  | sub =>
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨j,hj,he⟩ := hl t h
      exact ⟨j,List.mem_append_left _ hj,he⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,hj,he⟩ := hr u hu
      refine ⟨j,List.mem_append_right _ hj,?_⟩
      have h : (2 : Rat)^j * -u = ((-1 : Int) : Rat) * (2^j*u) := by
        simp only [Rat.intCast_neg,Rat.intCast_one]
        grind
      rw [h]
      exact (Depth.Local.int _).mul he
  | mul =>
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,hi,h₁⟩ := hl x hx
    obtain ⟨j,hj,h₂⟩ := hr y hy'
    refine ⟨i+j,List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,?_⟩
    have he : (2 : Rat)^(i+j) * (x*y) = (2^i * x)*(2^j * y) := by
      rw [← Rat.zpow_natCast, Int.natCast_add, Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
        Rat.zpow_natCast, Rat.zpow_natCast]
      grind
    rw [he]
    exact h₁.mul h₂
  | div => simp [expandOp] at ht

theorem covers_register (h : Code p) (u : Reg Rat) (hu : ∀ j, Covers [u j] (base j)) (i : Nat) :
    Covers (expandReg p u i) (paths p base i) := by
  induction h generalizing i with
  | nil => exact hu _
  | @append p j k op _ _ _ _ ih =>
    unfold expandReg at *
    rw [formal_sn,path_sn]
    simp only [put]
    by_cases hi : i = dest p
    · rw [if_pos hi,if_pos hi]
      exact covers_op _ (ih j) (ih k)
    · rw [if_neg hi,if_neg hi]
      exact ih _


theorem valuation_bound {t : Rat} {n : Int} (ht : Valuation t n)
    (h : Depth.Local ((2 : Rat)^d * t)) : -(d : Int) ≤ n := by
  obtain ⟨z,hz,he⟩ := ht
  by_cases hn : -(d : Int) ≤ n
  · exact hn
  have hm : 0 ≤ -(d : Int)-n-1 := by omega
  have hu := (Depth.Local.two.zpow _ hm).mul h
  apply False.elim
  apply unit_odd z hz _ hu
  rw [he, ← Rat.zpow_natCast]
  have hpow : (2 : Rat) * ((2 : Rat)^(-(d : Int)-n-1) * (2^(d : Int) * 2^n)) = 1 := by
    rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
      ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0),
      show -(d : Int)-n-1+((d : Int)+n) = -1 by omega]
    rw [Rat.zpow_neg,Rat.zpow_one,Rat.mul_inv_cancel _ (by decide)]
  rw [← Rat.mul_assoc (2^(d : Int)),← Rat.mul_assoc (2^(-(d : Int)-n-1)),
    ← Rat.mul_assoc (2 : Rat),hpow,Rat.one_mul]

/-- Remove the Boolean masks before expanding, by replacing every input
bit with one. Constants and the special half register remain in place. -/
def unmasked (B : Bank) (j : Nat) : Rat :=
  if j = 0 then 2⁻¹ else
  if j % 8 = 2 then (B.data (j/8) : Rat) else
  if j % 8 = 4 ∧ j/8 < B.a then 1 else
  if j % 8 = 6 ∧ j/8 < B.b then 1 else 0

theorem initial_bound (B : Bank) (j : Nat) : Covers [unmasked B j] (base j) := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  by_cases h : j = 0
  · subst j
    refine ⟨1,List.mem_cons_self,?_⟩
    rw [unmasked,if_pos rfl,Rat.pow_one,Rat.mul_inv_cancel _ (by decide)]
    exact Depth.Local.one
  · refine ⟨0,by simp [base,h],?_⟩
    rw [Rat.pow_zero,Rat.one_mul,unmasked,if_neg h]
    split
    · exact Depth.Local.int _
    split
    · exact Depth.Local.one
    split
    · exact Depth.Local.one
    · exact Depth.Local.zero

theorem theorem_9_5_expanded (n d : Nat) (hn : 2 ≤ n) (T : Nat → Bool) :
    ∃ (B : Bank) (p : List Step) (i : Nat),
      B.a + B.b = n ∧ Code p ∧ free p i ∧
      p.length * tradeoff n d ≤ 120 * 2^n ∧
      (∀ t ∈ expandReg p (unmasked B) i, ∀ j, Valuation t j → -(d : Int) ≤ j) ∧
      ∀ x, x < 2^n → ∃ z : Int, run p (init B x) i = (z : Rat) ∧ z % 2 = bit (T x) := by
  obtain ⟨B,p,i,ha,hp,hi,hc,hd,ho⟩ := theorem_9_5_upper n d hn T
  refine ⟨B,p,i,ha,hp,hi,hc,?_,ho⟩
  intro t ht j hj
  obtain ⟨k,hk,hl⟩ := covers_register hp _ (initial_bound B) i t ht
  have := valuation_bound hj hl
  have := hd k hk
  omega

end TensorLimits.Construction

