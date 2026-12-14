import Geometry.CompressionRecords

/-! Common lists of full extensions of partial readings (Theorem 9.7).
The family is independent of the tolerance and even modulus. -/
namespace TensorLimits.GraphCount
noncomputable section
open TensorLimits.Records TensorLimits.Rounding TensorLimits.Charge
open TensorLimits.Depth TensorLimits.Signatures
open scoped Classical
variable {A E I : Type} {d : ℕ} {g : Graph (Fin d) E I}

def extensions (G : DAG g) (k : E → ℚ) (mask : A → E → Bool) (b r : ℕ) :
    Set (A → Bool) :=
  {F | ∃ x : I → ℚ, AtDepth g k x r ∧ ∀ a, ∃ f : Fin d → ℚ,
    Circuit G (masked k mask a) x f ∧ Grid b (f g.root) ∧ F a = extension (f g.root)}

theorem covers (G : DAG g) (k : E → ℚ) (mask : A → E → Bool) (b r : ℕ)
    (x : I → ℚ) (hr : AtDepth g k x r) (f : A → Fin d → ℚ)
    (hf : ∀ a, Circuit G (masked k mask a) x (f a)) (hg : ∀ a, Grid b (f a g.root)) :
    ∃ F ∈ extensions G k mask b r, ∀ a i w K, w % 2 = 0 → 2 < K →
      Reads (f a g.root) i w K → F a = i :=
  ⟨_,⟨x,hr,fun a => ⟨f a,hf a,hg a,rfl⟩⟩,fun _ _ _ _ hw hk h => extends_reading hw hk h⟩

def listBits (p d e L : ℕ) :=
  min ((8+2*(e+(d-p)))*p) (11*d+(8+2*e+3*L)*p)

theorem extension_bound [Fintype A] [Fintype E] [Fintype I]
    (G : DAG g) (k : E → ℚ) (hk : ∀ e, Valuation (k e) 0)
    (mask : A → E → Bool) (b r : ℕ) :
    (extensions G k mask b r).ncard ≤ 2^listBits (Fintype.card I) d (min b r) (bits r) := by
  let X := extensions G k mask b r
  let F : X → A → Bool := Subtype.val
  have he : Set.range F = X := by ext y; exact ⟨by rintro ⟨x,rfl⟩; exact x.property,
    fun h => ⟨⟨y,h⟩,rfl⟩⟩
  have hF : ∀ y : X, ∃ x : I → ℚ, AtDepth g k x r ∧ ∀ a, ∃ f : Fin d → ℚ,
      Circuit G (masked k mask a) x f ∧ Grid b (f g.root) ∧ F y a = extension (f g.root) :=
    fun y => y.property
  choose x hs hu using hF
  choose f hc hg hv using hu
  choose P z hz hx using fun y => represents_exists G (x y)
  have hp y := bounded_of_valuation G (P y) k hk _ _ (hx y) (hz y) r (hs y)
  let e := min b r
  let u : A → Tree E I → ℚ := fun a => product (atomUnit (masked k mask a))
  let V := fun y a => rounding e (compile (P y) (expansions G) (u a))
  have hdata (y : X) (a : A) : Grid e (f y a g.root) ∧ deg (V y a) ≤ 2^e*r ∧
      Parity ((V y a).eval (z y)) (if F y a then 1 else 0) := by
    have hm := masked_extension G (P y) k hk (x y) (z y) (hx y) (hz y) b r
      (hs y) (P y) ⟨rfl,fun _ _ => ⟨Iff.rfl,rfl⟩⟩ (mask a) (f y a) (hc y a) (hg y a)
    rw [hv]
    exact ⟨hm.1,hm.2.1,hm.2.2.1⟩
  change X.ncard ≤ 2^listBits (Fintype.card I) d e (bits r)
  rw [← he]
  unfold listBits
  rcases le_total ((8+2*(e+(d-Fintype.card I)))*Fintype.card I)
      (11*d+(8+2*e+3*bits r)*Fintype.card I) with ht|ht
  · rw [min_eq_left ht]
    apply degree_count (fun a => rounding e (polynomial G (masked k mask a))) _ _ x F
    · intro y a
      rw [hv]
      have hq := (hdata y a).1
      have hv' := polynomial_value G _ _ _ (hc y a)
      exact (rounded_extension e (polynomial G (masked k mask a)) (x y) _ hq (by rw [hv']; exact Agree.refl _)).2.1
    · intro a
      unfold deg
      rw [rounding_wdeg,pow_add]
      exact Nat.mul_le_mul_left _ (internal_degree G _)
  · rw [min_eq_right ht]
    have hq : r ≤ 2^bits r := by
      have hi : r+1 ≤ 2^bits r := by simpa using bits_bound r
      omega
    have hh : 11*d+(8+2*e+3*bits r)*Fintype.card I =
        11*d+bits r*Fintype.card I+(8+2*(e+bits r))*Fintype.card I := by ring
    rw [hh]
    apply compress G r P hp F
    intro Y hy j hj
    let w := Classical.choice hy
    apply degree_count (V (j w)) (e+bits r) _ (fun i => z (j i))
    · intro i a
      change Parity ((V (j w) a).eval (z (j i))) (if F (j i) a then 1 else 0)
      unfold V
      rw [hj w i]
      exact (hdata _ _).2.2
    · intro a
      rw [pow_add]
      exact (hdata _ _).2.1.trans (Nat.mul_le_mul_left _ hq)

/-- Only the chosen positions have to be readable. Even the readout
modulus and the tolerance may vary from one position to the next. -/
theorem partial_shattering [Fintype A] [Fintype E] [Fintype I]
    (G : DAG g) (k : E → ℚ) (hk : ∀ e, Valuation (k e) 0)
    (mask : A → E → Bool) (b r m : ℕ) (v : Fin m → A)
    (h : ∀ t : Fin m → Bool, ∃ (x : I → ℚ) (f : A → Fin d → ℚ), AtDepth g k x r ∧
      (∀ a, Circuit G (masked k mask a) x (f a)) ∧ (∀ a, Grid b (f a g.root)) ∧
      ∀ i, ∃ (w : ℤ) (K : ℚ), w % 2 = 0 ∧ 2 < K ∧ Reads (f (v i) g.root) (t i) w K) :
    m ≤ listBits (Fintype.card I) d (min b r) (bits r) := by
  have hx (t : Fin m → Bool) : ∃ F ∈ extensions G k mask b r, ∀ i, F (v i) = t i := by
    obtain ⟨x,f,hr,hc,hb,ht⟩ := h t
    obtain ⟨F,hF,hh⟩ := covers G k mask b r x hr f hc hb
    refine ⟨F,hF,fun i => ?_⟩
    obtain ⟨w,K,hw,hk',he⟩ := ht i
    exact hh _ _ _ _ hw hk' he
  choose F hf he using hx
  have hi : Function.Injective F := by
    intro a c hac
    ext i
    rw [← he a,hac,he]
  have hl := Set.ncard_le_ncard (show Set.range F ⊆ extensions G k mask b r by
    rintro _ ⟨t,rfl⟩; exact hf t)
  rw [Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool] at hl
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (hl.trans (extension_bound G k hk mask b r))

theorem listBits_le (p g e L : ℕ) :
    listBits p (p+g) e L ≤ 19*(g+p*(1+e+min g L)) := by
  unfold listBits
  rw [Nat.add_sub_cancel_left]
  rcases le_total g L with h|h
  · rw [min_eq_left h]
    apply le_trans (min_le_left _ _)
    nlinarith
  · rw [min_eq_right h]
    apply le_trans (min_le_right _ _)
    nlinarith
end
end TensorLimits.GraphCount
