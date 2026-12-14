import Geometry.Faces
import Geometry.Charge
import TensorLimits.Records

/-! The active equalities for a local record are sparse supporting
hyperplanes. The construction retains repeated vertex occurrences. -/
namespace TensorLimits.GraphCount
noncomputable section
open TensorLimits.Records TensorLimits.Depth TensorLimits.Charge
open Finset
open scoped Classical

variable {E I : Type} {d : ℕ} {g : Graph (Fin d) E I}

def axis (v : Fin d) (j : Fin d) : ℤ := if j = v then 1 else 0

def normal (v : Fin d) : List (Fin d) → Fin d → ℤ
  | [] => -axis v
  | u :: l => axis u + normal v l

theorem normal_radius (v : Fin d) (l : List (Fin d)) :
    Faces.radius (normal v l) ≤ l.length+1 := by
  induction l with
  | nil => simp [normal,Faces.radius,axis,apply_ite Int.natAbs]
  | cons u l ih =>
    calc
      _ ≤ ∑ i, ((axis u i).natAbs + (normal v l i).natAbs) :=
        sum_le_sum fun i _ => Int.natAbs_add_le _ _
      _ = 1 + Faces.radius (normal v l) := by
        rw [sum_add_distrib]; simp [axis,Faces.radius,apply_ite Int.natAbs]
      _ ≤ _ := by simp only [List.length_cons]; omega

theorem normal_val (v : Fin d) (l : List (Fin d)) (m : Fin d → ℤ) :
    Faces.val (Faces.realVec m) (Faces.realVec (normal v l)) = ↑(mass m l - m v) := by
  change ∑ i, ((normal v l i:ℝ) * m i) = _
  induction l with
  | nil => simp [normal,mass,axis,ite_mul]
  | cons u l ih =>
    simp only [normal,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib,ih,mass]
    simp [axis,ite_mul,add_sub_assoc]

def marker (P : Profile g) := tag P.t P.m

theorem same_t {P Q : Profile g} (h : marker P = marker Q) : P.t = Q.t :=
  funext fun i => congrArg Prod.fst (congrFun h i)

theorem same_threshold {P Q : Profile g} (h : marker P = marker Q)
    (e : E) (he : 0 ≤ tau g P.t e) : threshold P e = threshold Q e := by
  refine threshold_eq P Q (same_t h) ?_ e he
  intro v hv
  have heq := congrArg Prod.snd (congrFun h v)
  simpa [marker,tag,← same_t h,not_lt.mpr hv,bits,modulus] using heq

def coeffVec (P : Profile g) (e : E) : Fin d → ℤ :=
  if 0 ≤ tau g P.t e then normal (g.src e) (g.kids e) else 0

def offset (P : Profile g) (e : E) : ℝ :=
  if 0 ≤ tau g P.t e then ↑(threshold P e - g.coeff e + P.t (g.src e)) else 0

theorem admissible {P Q : Profile g} (h : marker P = marker Q) :
    Faces.feasible (coeffVec P) (offset P) (Faces.realVec Q.m) := by
  intro e
  by_cases ha : 0 ≤ tau g P.t e
  · have hb := Records.feasible Q e (by rwa [← same_t h])
    unfold delta at hb
    rw [coeffVec,offset,if_pos ha,if_pos ha,normal_val,same_threshold h e ha,same_t h]
    exact_mod_cast (show threshold Q e - g.coeff e + Q.t (g.src e) ≤
      mass Q.m (g.kids e) - Q.m (g.src e) by omega)
  · have hz : Faces.realVec (0 : Fin d → ℤ) = 0 := by ext; simp [Faces.realVec]
    simp [coeffVec,offset,ha,hz]

def face (P Q : Profile g) : Set E :=
  Faces.active (coeffVec P) (offset P) (Faces.realVec Q.m)

theorem mem_face {P Q : Profile g} (h : marker P = marker Q)
    (e : E) (he : 0 ≤ tau g P.t e) :
    e ∈ face P Q ↔ delta Q e = threshold Q e := by
  change offset P e = Faces.val (Faces.realVec Q.m) (Faces.realVec (coeffVec P e)) ↔ _
  rw [offset,coeffVec,if_pos he,if_pos he,normal_val,same_threshold h e he,same_t h]
  rw [Int.cast_inj]
  unfold delta
  omega

theorem face_tags [Fintype E] (P : Profile g) :
    ∃ s : Finset (Set E), s.card ≤ 2^(5*d) ∧
      (∀ Q, marker P = marker Q → face P Q ∈ s) ∧
      (∀ Q R, marker P = marker Q → marker P = marker R → face P Q = face P R →
        SameRecord Q R) := by
  let a := coeffVec P
  let b := offset P
  let S := {A : Set E | ∃ x, Faces.feasible a b x ∧ Faces.active a b x = A}
  have hn : ∀ e, Faces.radius (a e) ≤ 3 := by
    intro e
    unfold a coeffVec
    split
    · exact (normal_radius _ _).trans (Nat.succ_le_succ (g.arity e))
    · simp [Faces.radius]
  refine ⟨S.toFinset,?_,?_,?_⟩
  · simpa [S,Set.ncard_eq_toFinset_card'] using Faces.sparse_faces a b 3 hn
  · intro Q h
    exact Set.mem_toFinset.mpr ⟨_,admissible h,rfl⟩
  · intro Q R h k he
    have hqr := h.symm.trans k
    refine ⟨same_t hqr,fun e ha => ⟨?_,same_threshold hqr e ha⟩⟩
    have hp : 0 ≤ tau g P.t e := by rwa [same_t h]
    rw [← mem_face h e hp,← mem_face k e hp,he]
end
end TensorLimits.GraphCount
