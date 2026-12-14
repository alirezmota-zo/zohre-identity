import Capacity.Obstruction

/-!
# Uniform shattering bounds

One polynomial parametrisation is fixed. Each labelling may choose a different
modulus, tolerance, number of summands and number of grid bits, even when
only a subset of the coordinates is tested. The two versions use either
the tolerance alone or the maximum of modulus and tolerance exponents.
-/
namespace Capacity
open Finset MvPolynomial
noncomputable section

variable {m d v D a p r L : ℕ}

def scale (both : Bool) (q : ℕ) (K : ℝ) : ℝ :=
  let t := 2*(Real.log K / Real.log 2)
  if both then max (q:ℝ) t else t

/-- One binary vector on the specified ordered subset has a single witness. -/
def Reads (Φ : Fin D → MvPolynomial (Fin p) ℤ) (f : Fin v → Fin D)
    (z : Fin v → Bool) (both : Bool) (B : ℝ) : Prop :=
  ∃ (M b q w : ℕ) (K : ℝ) (Z : Fin D → ℝ) (g : Fin v → ℤ),
    1 ≤ M ∧ 1 ≤ q ∧ 2^q ≤ w ∧ 2^8 ≤ K ∧
    (M:ℝ)*(1+(b:ℝ)/scale both q K) ≤ B ∧
    (fun i => (Z i : ℂ)) ∈ border Φ M ∧
    (∀ i, ∃ n : ℤ, (2:ℝ)^b * Z i = n) ∧
    (∀ i, |bit z i - (Z (f i) + (w:ℝ) * (g i : ℝ))| ≤ K⁻¹)

theorem restrict_border {M : ℕ} (Φ : Fin D → MvPolynomial (Fin p) ℤ) (f : Fin v → Fin D)
    (Z : Fin D → ℂ) (hz : Z ∈ border Φ M) :
    (Z ∘ f) ∈ border (Φ ∘ f) M := by
  refine map_mem_closure (f := fun x : Fin D → ℂ => x ∘ f) (by fun_prop) hz ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨u, by funext i; simp [sum_apply, value]⟩

private theorem fails {both : Bool} {B : ℝ}
    (Φ : Fin m → MvPolynomial (Fin p) ℤ)
    (hdeg : ∀ i, (Φ i).totalDegree ≤ a)
    (hnorm : ∀ i, ∑ u ∈ (Φ i).support, ((Φ i).coeff u).natAbs ≤ 2^p)
    (hm : m = 4*d) (hr : r = 8*p*L) (hL : 1 ≤ L) (ha : a+1 ≤ 2^L)
    (hmp : m ≤ 2^p) (hp : 2 ≤ p) (hd : r ≤ d)
    (hlarge : (if both then 64 else 16 : ℝ)*r*B < m) :
    ∃ z, ¬ Reads Φ id z both B := by
  obtain ⟨c, hne, hn, hc, hj⟩ := small Φ hdeg hnorm hd (count_lt hm hr hL ha hmp hp hd)
  obtain ⟨z, ho⟩ := jet_modulus c hc hn hne
  refine ⟨z, ?_⟩
  rintro ⟨M,b,q,w,K,Z,g,_,hq,hw,hK,hb,hZ,hgrid,he⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.succ_le_of_lt (by positivity)
  have drop := border_drop Φ c hc hr1 hd hj Z hZ
  have hw2 : 2 ≤ w := le_trans
    (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hq) hw
  have forward (hs : 16*(1+(b:ℝ)/(2*(Real.log K / Real.log 2)))*
      (↑(M*(r-1) : ℕ) : ℝ) < m) : False := by
    exact precision_obstruction c z hm hc hn (ho w hw2) Z hgrid drop g hK he hs
  cases both with
  | false =>
    simp only [scale, Bool.false_eq_true, if_false] at hb hlarge
    apply forward
    have hsub : (↑(M*(r-1) : ℕ) : ℝ) ≤ (M:ℝ)*r := by
      exact_mod_cast (Nat.mul_le_mul_left M (Nat.sub_le r 1))
    have h0 := log_lower hK
    have hpos : 0 < 2*(Real.log K / Real.log 2) := by linarith
    calc
      _ ≤ 16*(1+(b:ℝ)/(2*(Real.log K / Real.log 2)))*(M*r) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 16*r*(M*(1+(b:ℝ)/(2*(Real.log K / Real.log 2)))) := by ring
      _ ≤ 16*r*B := mul_le_mul_of_nonneg_left hb (by positivity)
      _ < _ := hlarge
  | true =>
    simp only [scale, if_true] at hb hlarge
    rcases budget_cases (m:=m) (r:=r) (b:=b) (q:=q) (M:=M) (log_lower hK)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity)) hlarge) with h|h
    · -- The reverse bound only uses the value at the unshifted target.
      -- Its original parity witness works here regardless of w.
      have hodd : OddAt c z := by simpa only [OddAt, bit, Nat.cast_ofNat] using ho 2 le_rfl
      exact modulus_obstruction c z hm hc hn hodd Z hgrid drop g hK hw he h.2 h.1
    · exact forward h

/-- A prescribed vector on an initial segment can be extracted from the
shattering hypothesis. The approximating output is projected continuously. -/
theorem shattering_bound (Φ : Fin D → MvPolynomial (Fin p) ℤ)
    (hdeg : ∀ i, (Φ i).totalDegree ≤ a)
    (hnorm : ∀ i, ∑ u ∈ (Φ i).support, ((Φ i).coeff u).natAbs ≤ 2^p)
    (hp : 2 ≤ p) (ha : 1 ≤ a) (hD : D ≤ 2^p)
    (f : Fin v ↪ Fin D) (both : Bool) (B : ℝ) (hB : 1 ≤ B)
    (hsh : ∀ z, Reads Φ f z both B) :
    (v:ℝ) ≤ (if both then 1024 else 256 : ℝ)*p*Nat.clog 2 (a+1)*B := by
  let L := Nat.clog 2 (a+1)
  let r := 8*p*L
  let d := v / 4
  let m := 4*d
  let C : ℝ := if both then 64 else 16
  have hl : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hr : 1 ≤ r := Nat.succ_le_of_lt (by unfold r; positivity)
  have hc : 16 ≤ C := by unfold C; split <;> norm_num
  have hcr : 16 ≤ C*r*B := by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    calc
      _ ≤ C := hc
      _ ≤ C*r := le_mul_of_one_le_right (by linarith) hr'
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hB
  have hmv : m ≤ v := Nat.mul_div_le v 4
  have hvm : (v:ℝ) < (m:ℝ)+4 := by
    exact_mod_cast (show v < m+4 by unfold m d; omega)
  by_contra! hv
  have hdouble : 2*(C*r*B) < v := by
    convert hv using 1
    unfold r C L
    push_cast
    split <;> ring
  have hlarge : C*r*B < m := by linarith
  have hd : r ≤ d := by
    have he : 4*(r:ℝ) ≤ C*r*B := by
      calc
        _ ≤ C*r := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hB
    have hi : 4*r < m := by exact_mod_cast lt_of_le_of_lt he hlarge
    unfold m at hi
    omega
  have hvD : v ≤ D := by simpa using Fintype.card_le_of_injective f f.injective
  let e := Fin.castLE hmv
  let u := (⇑f) ∘ e
  obtain ⟨z,hn⟩ := fails (Φ ∘ u) (fun i => hdeg (u i)) (fun i => hnorm (u i))
    (d:=d) rfl (r:=r) rfl hl (Nat.le_pow_clog (by decide : 1 < 2) (a+1))
    (hmv.trans (hvD.trans hD)) hp hd (both:=both) hlarge
  let z' := Function.extend e z (fun _ => false)
  obtain ⟨M,b,q,w,K,Z,g,hM,hq,hw,hK,hb,hZ,hgrid,he⟩ := hsh z'
  refine hn ⟨M,b,q,w,K,Z ∘ u,g ∘ e,hM,hq,hw,hK,hb,restrict_border Φ u _ hZ,
    fun i => hgrid (u i),?_⟩
  intro i
  have hi : z' (e i) = z i := (Fin.castLE_injective hmv).extend_apply z _ i
  simpa only [bit, hi, Function.comp_apply, u, id_eq] using he (e i)
end
end Capacity
