import RadixLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One step of the descending address construction.
Index k is R-1-j, so an increasing k visits addresses in decreasing order.
The error invariant is integer scaled to avoid any approximate arithmetic. -/
namespace Descending

variable {I S Z : Type} [Fintype S]

def Fits (B w : ℤ) (k : ℕ) (T Y : ℤ) : Prop :=
  ∃ g : ℤ, |B^(k+1) * (T + w*g) - w*Y| ≤ w*B^k

theorem preserve {B w T Y : ℤ} {k m : ℕ} (h : Fits B w k T Y) (hkm : k < m)
    (z : ℤ) : Fits B w k T (Y + B^m*z) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨u,hu⟩ := pow_dvd_pow B (show k+1 ≤ m by omega)
  refine ⟨g + u*z, ?_⟩
  rw [hu, show B^(k+1)*(T+w*(g+u*z))-w*(Y+B^(k+1)*u*z) =
    B^(k+1)*(T+w*g)-w*Y by ring]
  exact hg

theorem solve_digit {x : I → S → Z} {p : I → Prop} (h : Independent x p)
    (f m : ℕ) (T : I → ℤ) (D : S → Z → ℤ) {w : ℤ} (hw : 0 < w) :
    let B := (2:ℤ)^f
    ∃ c : S → Z → ℤ, (∀ s z, 0 ≤ c s z ∧ c s z < B) ∧
      ∀ i, p i → Fits B w m (T i) (rowSum x (fun s z => D s z + B^m*c s z) i) := by
  intro B
  let A := fun i => B^(m+1)*T i - w*rowSum x D i
  let δ := w*B^m
  have hb : 0 < B := by unfold B; positivity
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc,ht⟩ := digit_solution h f (fun i => A i / δ)
  refine ⟨c,hc,?_⟩
  intro i hi
  obtain ⟨g,hg⟩ := ht i hi
  change rowSum x c i - A i / δ = B*g at hg
  have hdv : A i / δ = rowSum x c i - B*g := by omega
  refine ⟨g,?_⟩
  rw [update_sum]
  have he : B^(m+1)*(T i+w*g)-w*(rowSum x D i+B^m*rowSum x c i) = A i % δ := by
    rw [Int.emod_def, hdv]
    unfold A δ
    ring
  rw [he, abs_of_nonneg (Int.emod_nonneg _ hd.ne')]
  exact (Int.emod_lt_of_pos _ hd).le

/-- The suffix table assigns only powers at previously used levels.
This bound tracks gaps in the occupied digit levels as well. -/
def Bounded (B : ℤ) (marked : ℕ → Prop) (m : ℕ) (D : S → Z → ℤ) : Prop :=
  ∀ r : ℕ, (∀ u < m, marked u → u < r) → ∀ s z, 0 ≤ D s z ∧ D s z < B^r

omit [Fintype S] in
theorem add_digit {B : ℤ} (hb : 1 ≤ B) {marked : ℕ → Prop} {m : ℕ}
    (hm : marked m) {D c : S → Z → ℤ} (hD : Bounded B marked m D)
    (hc : ∀ s z, 0 ≤ c s z ∧ c s z < B) :
    Bounded B marked (m+1) (fun s z => D s z + B^m*c s z) := by
  intro r hr s z
  have hmr := hr m (Nat.lt_succ_self m) hm
  obtain ⟨hd,hd'⟩ := hD m (fun _ hu _ => hu) s z
  obtain ⟨hv,hv'⟩ := hc s z
  have hp : 0 ≤ B^m := pow_nonneg (by omega) _
  refine ⟨add_nonneg hd (mul_nonneg hp hv), ?_⟩
  apply lt_of_lt_of_le _ (pow_le_pow_right₀ hb (show m+1 ≤ r by omega))
  rw [pow_succ]
  have hprod := mul_le_mul_of_nonneg_left (show c s z ≤ B-1 by omega) hp
  linarith

#print axioms preserve
#print axioms solve_digit
#print axioms add_digit
end Descending
