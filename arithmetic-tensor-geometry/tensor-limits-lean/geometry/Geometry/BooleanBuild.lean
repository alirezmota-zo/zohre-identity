import Geometry.BooleanLower

/-! # Compiling shared Boolean selections into the counted circuit syntax

A bank is a legal circuit together with all its intermediate wire values.
Appending a gate preserves each earlier value. Only the three standard
Boolean operations are needed.
-/
namespace TensorLimits.BooleanPrediction
open TensorLimits.Shapes (Input)
noncomputable section

def Basis (op : Bool → Bool → Bool) : Prop :=
  op = (fun x y => x && y) ∨ op = (fun x y => x || y) ∨ op = (fun x _ => !x)

def Standard {n s : ℕ} (C : Code n s) : Prop := ∀ i, Basis (C.1 i).1

structure Bank (n : ℕ) where
  size : ℕ
  code : Code n size
  legal : Legal code
  standard : Standard code

namespace Bank
variable {n s : ℕ} {P Q R : Bank n} {f g : Input n → Bool}

def empty (n : ℕ) : Bank n :=
  ⟨0, (Fin.elim0, .inr false), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

def Ready (P : Bank n) (f : Input n → Bool) : Prop :=
  ∃ w : Wire n P.size, ∀ x, read x (stage P.code x P.size) w = f x

def Grows (P Q : Bank n) : Prop := ∀ f, P.Ready f → Q.Ready f

lemma Grows.refl (P : Bank n) : Grows P P := fun _ h => h

lemma Grows.trans (h : Grows P Q) (k : Grows Q R) : Grows P R :=
  fun f hf => k f (h f hf)

lemma Ready.extend (h : P.Ready f) (k : Grows P Q) : Q.Ready f := k f h

lemma constant (P : Bank n) (b : Bool) : P.Ready (fun _ => b) := ⟨.inr b, fun _ => rfl⟩
lemma input (P : Bank n) (i : Fin n) : P.Ready (fun x => x i) := ⟨.inl (.inl i),fun _ => rfl⟩

lemma output (hf : P.Ready f) : ∃ C : Code n P.size, Legal C ∧ Standard C ∧ eval C = f := by
  obtain ⟨w,hw⟩ := hf
  let C : Code n P.size := (P.code.1,w)
  refine ⟨C,P.legal,P.standard,?_⟩
  funext x
  have h : stage C x P.size = stage P.code x P.size := by
    symm
    exact (equations C P.legal x _).mp ((equations P.code P.legal x _).mpr rfl)
  rw [eval,h]
  exact hw x

private def lift : Wire n s → Wire n (s+1)
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr j) => .inl (.inr j.castSucc)
  | .inr b => .inr b

private lemma read_lift (x : Input n) (y : Fin s → Bool) (t : Bool) (w : Wire n s) :
    read x (Fin.snoc y t) (lift w) = read x y w := by
  rcases w with (i|i)|i <;> simp [lift,read]

private def append (C : Code n s) (op : Bool → Bool → Bool) (u v : Wire n s) :
    Code n (s+1) :=
  (Fin.snoc (fun i => ((C.1 i).1, fun b => lift ((C.1 i).2 b)))
    (op, fun b => if b then lift v else lift u), .inl (.inr (Fin.last s)))

private lemma append_legal (C : Code n s) (hc : Legal C) (op : Bool → Bool → Bool)
    (u v : Wire n s) : Legal (append C op u v) := by
  have hl (w : Wire n s) (j : Fin (s+1)) (h : lift w = .inl (.inr j)) :
      ∃ i : Fin s, w = .inl (.inr i) ∧ j = i.castSucc := by
    rcases w with (i|i)|i <;> simp [lift] at h
    exact ⟨i,rfl,h.symm⟩
  intro i b j h
  cases i using Fin.lastCases with
  | cast i =>
    simp only [append,Fin.snoc_castSucc] at h
    obtain ⟨k,hk,rfl⟩ := hl _ _ h
    exact Fin.castSucc_lt_castSucc_iff.mpr (hc i b k hk)
  | last =>
    simp only [append, Fin.snoc_last] at h
    split at h
    all_goals
      obtain ⟨k,_,rfl⟩ := hl _ _ h
      exact Fin.castSucc_lt_last _

private lemma append_standard (C : Code n s) (hc : Standard C) (op : Bool → Bool → Bool)
    (ho : Basis op) (u v : Wire n s) : Standard (append C op u v) := by
  intro i
  cases i using Fin.lastCases with
  | cast i => simpa only [append, Fin.snoc_castSucc] using hc i
  | last => simpa only [append, Fin.snoc_last] using ho

lemma gate (op : Bool → Bool → Bool) (ho : Basis op) (hf : P.Ready f) (hg : P.Ready g) :
    ∃ Q : Bank n, Grows P Q ∧ Q.size = P.size+1 ∧ Q.Ready (fun x => op (f x) (g x)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  let Q : Bank n := ⟨_, append P.code op u v, append_legal _ P.legal _ _ _,
    append_standard _ P.standard _ ho _ _⟩
  have h (x : Input n) : stage Q.code x Q.size =
      Fin.snoc (stage P.code x P.size) (op (f x) (g x)) := by
    symm
    apply (equations Q.code Q.legal x _).mp
    intro i
    change Fin (P.size+1) at i
    cases i using Fin.lastCases with
    | cast i =>
      simp only [Q,step,append,Fin.snoc_castSucc,read_lift]
      exact (equations P.code P.legal x _).mpr rfl i
    | last => simp [Q,step,append,read_lift,hu,hv]
  refine ⟨Q,?_,rfl,?_⟩
  · rintro t ⟨w,hw⟩
    refine ⟨lift w,fun x => ?_⟩
    rw [h,read_lift,hw]
  · refine ⟨.inl (.inr (Fin.last P.size)),fun x => ?_⟩
    rw [h,read,Fin.snoc_last]

lemma mux {t : Input n → Bool} (ht : P.Ready t) (hf : P.Ready f) (hg : P.Ready g) :
    ∃ Q : Bank n, Grows P Q ∧ Q.size = P.size+4 ∧ Q.Ready (fun x => if t x then f x else g x) := by
  obtain ⟨A,hA,ha,hnt⟩ := gate _ (Or.inr (Or.inr rfl)) ht ht
  obtain ⟨B,hB,hb,h1⟩ := gate _ (Or.inl rfl) (ht.extend hA) (hf.extend hA)
  obtain ⟨C,hC,hc,h2⟩ := gate _ (Or.inl rfl) (hnt.extend hB) (hg.extend (hA.trans hB))
  obtain ⟨D,hD,hd,h3⟩ := gate _ (Or.inr (Or.inl rfl)) (h1.extend hC) h2
  refine ⟨D,hA.trans (hB.trans (hC.trans hD)),by omega,?_⟩
  convert h3 using 1
  funext x
  cases t x <;> simp

end Bank
end
end TensorLimits.BooleanPrediction
