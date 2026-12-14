import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Int
import TensorLimits.RatioDegree

/-! A bound for arbitrary finite sets of distinguishable inputs gives
a single fixed-length encoding on the entire space of inputs. -/
noncomputable section
namespace TensorLimits.RatioEncoding
open Finset Function
open scoped Classical

theorem local_prime {p : ℕ} (hp : p.Prime) : LocalRatios.Prime (p : ℤ) :=
  ⟨by exact_mod_cast hp.one_lt, fun {_ _} h => (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h⟩

theorem encoding {A B : Type} [Nonempty A] (f : A → B) (w : ℕ)
    (bound : ∀ (X : Type) [Fintype X] (v : X → A),
      Injective (fun x => f (v x)) → Fintype.card X ≤ 2^w) :
    ∃ (write : A → Fin w → Bool) (read : (Fin w → Bool) → B),
      ∀ a, read (write a) = f a := by
  let Y := Set.range f
  let h : Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  let rep : Y → A := surjInv h
  have eq (u : Y) : f (rep u) = u.val := congrArg Subtype.val (surjInv_eq h u)
  have small (X : Type) [Fintype X] (e : X ↪ Y) : Fintype.card X ≤ 2^w := by
    refine bound X (fun x => rep (e x)) (fun x y hxy => e.injective (Subtype.ext ?_))
    exact (eq (e x)).symm.trans (hxy.trans (eq (e y)))
  have hfin : Finite Y := by
    by_contra hn
    letI : Infinite Y := not_finite_iff_infinite.mp hn
    let e : Fin (2^w+1) ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    have ht := small _ (e.trans (Infinite.natEmbedding Y))
    rw [Fintype.card_fin] at ht
    exact Nat.not_succ_le_self _ ht
  letI := Fintype.ofFinite Y
  have sz : Fintype.card Y ≤ Fintype.card (Fin w → Bool) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
      small Y (Embedding.refl Y)
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le sz
  letI : Nonempty (↥Y) := ⟨Set.rangeFactorization f (Classical.arbitrary A)⟩
  refine ⟨fun a => e (Set.rangeFactorization f a), fun z => (invFun e z).val, ?_⟩
  intro a
  exact congrArg Subtype.val (leftInverse_invFun e.injective (Set.rangeFactorization f a))

theorem split_count {X Y : Type} [Fintype X] (g : X → Y) {b c : ℕ}
    (hs : ∀ (T : Type) [Fintype T] (v : T → X),
      Injective (fun x => g (v x)) → Fintype.card T ≤ b)
    (hf : ∀ (y : Y) (T : Type) [Fintype T] (v : T → X),
      Injective v → (∀ t, g (v t) = y) → Fintype.card T ≤ c) :
    Fintype.card X ≤ b*c := by
  let t := univ.image g
  have ht : t.card ≤ b := by
    have h (y : ↥t) : ∃ x, g x = y.val := by
      obtain ⟨x,_,he⟩ := mem_image.mp y.property
      exact ⟨x,he⟩
    choose v hv using h
    rw [← Fintype.card_coe]
    exact hs _ v (fun x y he => Subtype.ext ((hv x).symm.trans (he.trans (hv y))))
  have hu (y : Y) : #{x | g x = y} ≤ c := by
    let T := {x : X | g x = y}
    have h := hf y T Subtype.val Subtype.val_injective (fun x => x.property)
    simpa only [T, Fintype.card_subtype] using h
  calc
    _ = ∑ y ∈ t, #{x | g x = y} := by
      rw [← Finset.card_univ]
      exact card_eq_sum_card_image g univ
    _ ≤ ∑ _y ∈ t, c := sum_le_sum (fun y _ => hu y)
    _ = t.card * c := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ht

end TensorLimits.RatioEncoding
