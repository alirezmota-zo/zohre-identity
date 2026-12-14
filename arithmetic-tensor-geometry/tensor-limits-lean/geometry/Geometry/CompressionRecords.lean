import Geometry.FixedGraph
import Geometry.RefinedFaces
import TensorLimits.Stable

/-! A record for rounding only needs the leaf residues and two
families of supporting faces. The modulus r+1 need not be dyadic. -/
namespace TensorLimits.GraphCount
noncomputable section
open TensorLimits.Records TensorLimits.Rounding TensorLimits.Charge
open Finset
open scoped Classical

variable {E I X : Type} {d : ℕ} {g : Graph (Fin d) E I}

abbrev Header (d r : ℕ) (I : Type) := (Fin d → Bool) × (I → Fin (r+1))

def header (r : ℕ) (P : Profile g) : Header d r I :=
  (fun v => decide (0 ≤ P.t v),fun i =>
    ⟨(P.m (g.leaf i) % ((r:ℤ)+1)).toNat, by
      have := Int.emod_lt_of_pos (P.m (g.leaf i)) (show 0 < (r:ℤ)+1 by omega)
      omega⟩)

theorem same_flags {r : ℕ} {P Q : Profile g} (h : header r P = header r Q) :
    Shared P Q := by
  intro v
  simpa [header] using congrFun (congrArg Prod.fst h) v

theorem active_mod (G : DAG g) {r : ℕ} {P Q : Profile g}
    (h : header r P = header r Q) (ht : minima P = minima Q) :
    ∀ v, 0 ≤ P.t v → P.m v % ((r:ℤ)+1) = Q.m v % ((r:ℤ)+1) := by
  apply propagate G P Q _ (same_flags h)
  · intro e he
    have hh := (enabled_iff (same_flags h) e).mp he
    have hiff : e ∈ minima P ↔ e ∈ minima Q := by rw [ht]
    simpa [minima,he,hh] using hiff
  · intro i
    have hval := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
    simp only [header] at hval
    have hp := Int.emod_nonneg (P.m (g.leaf i)) (show (r:ℤ)+1 ≠ 0 by omega)
    have hq := Int.emod_nonneg (Q.m (g.leaf i)) (show (r:ℤ)+1 ≠ 0 by omega)
    omega

theorem shallow (G : DAG g) {r : ℕ} {P Q : Profile g}
    (h : header r P = header r Q) (ht : minima P = minima Q)
    (hl : low ((r:ℤ)+1) P = low ((r:ℤ)+1) Q)
    (e : E) (he : Enabled P e) (hs : edgeSlack P e ≤ (r:ℤ)) :
    edgeSlack P e = edgeSlack Q e := by
  have hm := slack_mod (active_mod G h ht) e he
  have hd := Int.emod_eq_of_lt (slack_nonneg P e he) (show edgeSlack P e < (r:ℤ)+1 by omega)
  have hlow : e ∈ low ((r:ℤ)+1) P := ⟨he,hd.symm⟩
  rw [hl] at hlow
  exact hd.symm.trans (hm.trans hlow.2.symm)

theorem stable (G : DAG g) {r : ℕ} {P Q : Profile g}
    (hp : Bounded P (expansions G) r) (hq : Bounded Q (expansions G) r)
    (h : header r P = header r Q) (ht : minima P = minima Q)
    (hl : low ((r:ℤ)+1) P = low ((r:ℤ)+1) Q) (u : Tree E I → ℚ) :
    compile P (expansions G) u = compile Q (expansions G) u :=
  stable_expansions G P Q r hp hq (same_flags h) (active_mod G h ht)
    (shallow G h ht hl) (shallow G h.symm ht.symm hl.symm) u

theorem header_card [Fintype I] (d r : ℕ) :
    Fintype.card (Header d r I) ≤ 2^(d+bits r*Fintype.card I) := by
  simp only [Header,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa using bits_bound r) _)

theorem compress [Fintype E] [Fintype I] {A : Type} [Fintype A]
    (G : DAG g) (r : ℕ) (P : X → Profile g) (hp : ∀ x, Bounded (P x) (expansions G) r)
    (F : X → A) (C : ℕ)
    (hf : ∀ (Y : Type) [Nonempty Y] (f : Y → X),
      (∀ i j u, compile (P (f i)) (expansions G) u = compile (P (f j)) (expansions G) u) →
      (Set.range (fun i => F (f i))).ncard ≤ 2^C) :
    (Set.range F).ncard ≤ 2^(11*d + bits r*Fintype.card I + C) := by
  let H := Header d r I
  let B : ℤ := (r:ℤ)+1
  have hb : 0 < B := by unfold B; omega
  calc
    _ ≤ (univ : Finset H).card * (2^(5*d) * (2^(5*d) * 2^C)) := by
      apply split_count F (fun x => header r (P x)) univ (fun _ => mem_univ _)
      intro Y hy f h
      let y := Classical.choice hy
      obtain ⟨s,hs,hq⟩ := minima_count (P (f y))
      apply le_trans _ (Nat.mul_le_mul_right _ hs)
      apply split_count _ (fun i => minima (P (f i))) s (fun i => hq _ (same_flags (h y i)))
      intro Z hz j hj
      let z := Classical.choice hz
      obtain ⟨t,ht,hv⟩ := low_count (P (f (j z))) B hb
      apply le_trans _ (Nat.mul_le_mul_right _ ht)
      apply split_count _ (fun i => low B (P (f (j i)))) t (fun i =>
        hv _ (same_flags (h _ _)) (slack_mod (active_mod G (h _ _) (hj z i))))
      intro W hw k hk
      exact hf W (fun i => f (j (k i))) (fun i l =>
        stable G (hp _) (hp _) (h _ _) (hj _ _) (hk i l))
    _ ≤ 2^(d+bits r*Fintype.card I) * (2^(5*d) * (2^(5*d) * 2^C)) := by
      rw [card_univ]
      exact Nat.mul_le_mul_right _ (header_card (I:=I) d r)
    _ = _ := by rw [← pow_add,← pow_add,← pow_add]; congr 1; omega
end
end TensorLimits.GraphCount
