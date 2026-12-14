import TensorLimits.Rounding
import TensorLimits.Expansion

/-! Recovering local minimum residues on the active subgraph. -/
namespace TensorLimits.Records
open TensorLimits.Depth

variable {V E I : Type} {g : Graph V E I}

/-- Restriction of the existing atom slack to nonleaf summands. -/
def edgeSlack (P : Profile g) (e : E) :=
  g.coeff e + mass P.m (g.kids e) - P.m (g.src e)

def Enabled (P : Profile g) (e : E) := 0 ≤ tau g P.t e
def Shared (P Q : Profile g) := ∀ v, 0 ≤ P.t v ↔ 0 ≤ Q.t v

theorem slack_nonneg (P : Profile g) (e : E) (h : Enabled P e) : 0 ≤ edgeSlack P e := by
  obtain ⟨s,hs,hl,he,_⟩ := build P e h
  have := P.lower _ _ hs hl
  unfold Opt at he
  unfold edgeSlack
  omega

theorem enabled_iff {P Q : Profile g} (h : Shared P Q) (e : E) :
    Enabled P e ↔ Enabled Q e := by
  have cond (P : Profile g) : Enabled P e ↔
      0 ≤ P.t (g.src e) ∧ ∀ v ∈ g.kids e, 0 ≤ P.t v := by
    unfold Enabled
    obtain ⟨ha,hb⟩ := tau_le g P.t e
    constructor
    · intro h
      exact ⟨Int.le_trans h ha,fun v hv => Int.le_trans h (hb v hv)⟩
    · rintro ⟨hx,hy⟩
      have := neg_tau g P.t e 0 (by omega) (fun v hv => by have := hy v hv; omega)
      omega
  rw [cond,cond]
  simp only [h _]


theorem active_choice (P : Profile g) (v : V) (hv : 0 ≤ P.t v) :
    (∃ i, g.leaf i = v) ∨
    (∃ e, g.src e = v ∧ Enabled P e ∧ edgeSlack P e = 0) := by
  obtain ⟨s,hs,hl,he,a,ha,hn⟩ := P.attained _ hv
  cases a with
  | inr i => exact .inl ⟨i,hn⟩
  | inl e =>
    change g.src e = v at hn
    have ht := through_kids P e hs hl ha
    have hh : Enabled P e := by unfold Enabled; omega
    refine .inr ⟨e,hn,hh,?_⟩
    have hu := delta_le P e hs hl ha (by omega)
    have hl' := slack_nonneg P e hh
    unfold delta at hu
    rw [hn] at hu
    unfold edgeSlack at hl' ⊢
    rw [hn] at hl' ⊢
    omega

private theorem mass_mod (m n : V → Int) (B : Int) (vs : List V)
    (h : ∀ v ∈ vs, m v % B = n v % B) : mass m vs % B = mass n vs % B := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [mass,mass,Int.add_emod,Int.add_emod (n v),h v (by simp),
      ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

/-- A source residue is determined by the residues on the children of
any minimising edge. The rank induction follows only enabled edges. -/
theorem propagate (G : DAG g) (P Q : Profile g) (B : Int)
    (h : Shared P Q)
    (hm : ∀ e, Enabled P e → (edgeSlack P e = 0 ↔ edgeSlack Q e = 0))
    (hl : ∀ i, P.m (g.leaf i) % B = Q.m (g.leaf i) % B)
    (v : V) (hv : 0 ≤ P.t v) : P.m v % B = Q.m v % B := by
  rcases active_choice P v hv with ⟨i,rfl⟩ | ⟨e,rfl,he,he'⟩
  · exact hl i
  · have heq := (hm e he).mp he'
    have hchild (w : V) (hw : w ∈ g.kids e) : P.m w % B = Q.m w % B := by
      have hq : 0 ≤ Q.t w := Int.le_trans ((enabled_iff h e).mp he) ((tau_le g Q.t e).2 w hw)
      exact propagate G P Q B h hm hl w ((h w).mpr hq)
    have hmass := mass_mod P.m Q.m B (g.kids e) hchild
    unfold edgeSlack at he' heq
    rw [show P.m (g.src e) = g.coeff e + mass P.m (g.kids e) by omega,
      show Q.m (g.src e) = g.coeff e + mass Q.m (g.kids e) by omega,
      Int.add_emod,Int.add_emod _ (mass Q.m _),hmass]
termination_by G.rank v
decreasing_by subst_vars; exact G.decreases e w hw

theorem slack_mod {P Q : Profile g} {B : Int}
    (h : ∀ v, 0 ≤ P.t v → P.m v % B = Q.m v % B)
    (e : E) (he : Enabled P e) : edgeSlack P e % B = edgeSlack Q e % B := by
  obtain ⟨hv,hc⟩ := tau_le g P.t e
  have hmass := mass_mod P.m Q.m B (g.kids e)
    (fun w hw => h w (Int.le_trans he (hc w hw)))
  unfold edgeSlack
  rw [Int.sub_emod,Int.sub_emod _ (Q.m _),
    Int.add_emod,Int.add_emod _ (mass Q.m _),hmass,h _ (Int.le_trans he hv)]

end TensorLimits.Records


