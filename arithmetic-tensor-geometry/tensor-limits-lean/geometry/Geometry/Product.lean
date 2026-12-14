import Geometry.Compression
import TensorLimits.Depth

/-! Truncated products with Boolean masks and local rational increments.
The exponents may vary from summand to summand. -/
namespace TensorLimits.Products
open TensorLimits.Signatures TensorLimits.Weights TensorLimits.Depth
open scoped Classical
noncomputable section

variable {I J X : Type} [Fintype I] {K : I → ℝ} {z : X → I → ℚ}

def scaled (K : I → ℝ) (t : ℝ) (e : I → ℕ) (d : ℕ) : Prop :=
  wt K e ≤ d / t

theorem scaled_rules {t : ℝ} (ht : 0 < t) : WeightRules (scaled K t) where
  unit := by simp [scaled,wt]
  mul {e f d l} he hf := by
    unfold scaled wt at *
    simp only [Nat.cast_add, add_div, Finset.sum_add_distrib]
    exact add_le_add he hf
  mono h hl := h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) ht.le)

theorem constant {W : (I → ℕ) → ℕ → Prop} (hw : WeightRules W) (d : ℕ) (q : ℚ) :
    Weighted W (allIndices I) z d (fun _ => q) := by
  have h := Weighted.term (is := allIndices I) (u := z) (hw.mono hw.unit (Nat.zero_le d))
  simpa only [powerProduct_zero,mul_one] using h.smul q

theorem linear (i : I) :
    Weighted (scaled K (K i)) (allIndices I) z 1 (fun x => z x i) := by
  let e := fun j : I => if j = i then 1 else 0
  have he : scaled K (K i) e 1 := by
    simp [scaled,wt,e,ite_div]
  have hm (u : I → ℚ) (l : List I) :
      powerProduct u e l = (l.map fun j => (u j)^(e j)).prod := by
    induction l with
    | nil => simp [powerProduct]
    | cons j l h => simp [powerProduct,h]
  have hval (x : X) : powerProduct (z x) e (allIndices I) = z x i := by
    rw [hm,allIndices,Finset.prod_map_toList]
    rw [Finset.prod_eq_single i]
    · simp [e]
    · intro b _ hne; simp [e,hne]
    · simp
  simpa only [hval] using Weighted.term (is := allIndices I) (u := z) he

theorem degree_one {t : ℝ} (ht : 0 < t) {d : ℕ} {P : X → ℚ}
    (h : Weighted (scaled K t) (allIndices I) z d P) (hd : (d:ℝ) ≤ t) :
    Weighted (allowed K) (allIndices I) z 1 P := by
  induction h with
  | term he =>
    apply Weighted.term
    apply le_trans he
    simpa using (div_le_one ht).mpr hd
  | add _ _ ih jh => exact ih.add jh
  | smul q _ ih => exact ih.smul q

theorem product_local {u : X → J → ℚ} (hu : ∀ x i, Local (u x i)) (x : X) (s : Finset J) :
    Local (∏ i ∈ s, u x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Local.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hu x i).mul ih

theorem truncate {t : ℝ} (ht : 0 < t) (φ : J → I) (hφ : ∀ i, K (φ i) = t)
    (mask : J → Bool) (u : X → J → ℚ)
    (hu : ∀ x i, u x i = (if mask i then 1 else 0) + 2*z x (φ i))
    (hz : ∀ x i, Local (z x i)) (s : Finset J) (d : ℕ) :
    ∃ P : X → ℚ, Weighted (scaled K t) (allIndices I) z d P ∧
      ∀ x, ∃ e, Local e ∧ (∏ i ∈ s, u x i) = P x + 2^(d+1) * e := by
  have hw : WeightRules (scaled K t) := scaled_rules ht
  have hm (i : J) : Local (if mask i then 1 else 0) := by
    split <;> first | exact Local.one | exact Local.zero
  have hloc (x : X) (i : J) : Local (u x i) := by
    rw [hu]
    exact (hm i).add (Local.two.mul (hz _ _))
  induction s using Finset.induction_on generalizing d with
  | empty =>
    exact ⟨fun _ => 1,constant hw d 1,fun x => ⟨0,Local.zero,by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨P,hP,hE⟩ := ih d
    let m : ℚ := if mask i then 1 else 0
    have hm' : Local m := hm i
    cases d with
    | zero =>
      refine ⟨_,hP.smul m,?_⟩
      intro x
      obtain ⟨e,he,h⟩ := hE x
      refine ⟨m*e + z x (φ i)*(∏ j ∈ s, u x j),
        (hm'.mul he).add ((hz _ _).mul (product_local hloc x s)),?_⟩
      rw [Finset.prod_insert hi,hu, h]
      dsimp [m]
      ring
    | succ d =>
      obtain ⟨Q,hQ,hF⟩ := ih d
      have hlin : Weighted (scaled K t) (allIndices I) z 1 (fun x => z x (φ i)) := by
        simpa only [hφ i] using (linear (K := K) (z := z) (φ i))
      have hmul := Weighted.mul hw hlin hQ
      rw [Nat.add_comm] at hmul
      refine ⟨_,(hP.smul m).add (hmul.smul 2),?_⟩
      intro x
      obtain ⟨e,he,h⟩ := hE x
      obtain ⟨f,hf,g⟩ := hF x
      refine ⟨m*e + z x (φ i)*f,(hm'.mul he).add ((hz _ _).mul hf),?_⟩
      rw [Finset.prod_insert hi,hu,add_mul,h]
      have eq : P x + 2^(d+1+1)*e = Q x + 2^(d+1)*f := h.symm.trans g
      rw [show 2 * z x (φ i) * (P x + 2^(d+1+1)*e) =
                2 * z x (φ i) * (Q x + 2^(d+1)*f) from congrArg _ eq]
      dsimp [m]
      ring

theorem parity_of_agree {a b : ℚ} {r : ℤ} (h : Agree a b) (ha : Parity a r) :
    Parity b r := by
  obtain ⟨e,⟨c,u,hu,he⟩,hab⟩ := h
  obtain ⟨d,n,hd,ha,hn⟩ := ha
  refine ⟨u*d,u*n-2*d*c,?_,?_,?_⟩
  · rw [Int.mul_emod,hu,hd]; decide
  · rw [hab] at ha
    push_cast
    calc
      (u:ℚ)*d*b = u*(d*(b+2*e)) - 2*d*(e*u) := by ring
      _ = _ := by rw [ha,he]
  · rw [Int.sub_emod,Int.mul_emod u,hu,Int.one_mul,Int.emod_emod,hn]
    have hh : (2*d*c)%2 = 0 := by rw [mul_assoc,Int.mul_emod 2]; simp
    rw [hh,sub_zero,Int.emod_emod]

theorem sum_weighted (s : Finset J) (P : J → X → ℚ)
    (h : ∀ j, Weighted (allowed K) (allIndices I) z 1 (P j)) :
    Weighted (allowed K) (allIndices I) z 1 (fun x => ∑ j ∈ s, P j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant (z := z) (rules K) 1 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem sum_agree (s : Finset J) (P Q : J → ℚ)
    (h : ∀ j, Agree (P j) (Q j)) :
    Agree (∑ j ∈ s, P j) (∑ j ∈ s, Q j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Agree.refl 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

variable {M k N : ℕ}

theorem normalized_bound (r : Fin M → ℕ) (mask : Fin M → Fin k → Fin N → Bool)
    (u z : X → Fin M → Fin k → Fin N → ℚ) (f : (Fin k → Fin N) → X → Bool)
    (hu : ∀ x j i a, u x j i a = (if mask j i a then 1 else 0) + 2*z x j i a)
    (hz : ∀ x j i a, Local (z x j i a))
    (hf : ∀ a x, Parity (∑ j, ((2:ℚ)^r j)⁻¹ * ∏ i, u x j i (a i)) (if f a x then 1 else 0))
    (hh : 1 ≤ (words f).ncard) :
    Real.log (words f).ncard / Real.log 2 ≤
      2*(k:ℝ)*N*(∑ j, Real.log (12*(1+(r j:ℝ)))) / Real.log 2 := by
  let T := Fin M × Fin k × Fin N
  let Z : X → T → ℚ := fun x t => z x t.1 t.2.1 t.2.2
  let K : T → ℝ := fun t => 1 + (r t.1 : ℝ)
  have hk : ∀ i, 1 ≤ K i := fun i => by simp [K]
  have hterm (a : Fin k → Fin N) (j : Fin M) :
      ∃ P : X → ℚ, Weighted (allowed K) (allIndices T) Z 1 P ∧
        ∀ x, Agree (((2:ℚ)^r j)⁻¹ * ∏ i, u x j i (a i)) (P x) := by
    let φ : Fin k → T := fun i => (j,i,a i)
    have ht : 0 < 1 + (r j : ℝ) := by positivity
    obtain ⟨P,hP,he⟩ := truncate (K := K) (z := Z) ht φ (fun _ => rfl)
      (fun i => mask j i (a i)) (fun x i => u x j i (a i))
      (fun x i => hu x j i (a i)) (fun _ _ => hz _ _ _ _) Finset.univ (r j)
    refine ⟨_,(degree_one ht hP (by linarith)).smul (((2:ℚ)^r j)⁻¹),?_⟩
    intro x
    obtain ⟨e,hel,heq⟩ := he x
    refine ⟨e,hel,?_⟩
    change (∏ i, u x j i (a i)) = P x + 2^(r j+1)*e at heq
    rw [heq,pow_succ,mul_add,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  choose P hp ha using hterm
  have hmain := lemma_9_2 (f := f) hk (fun a => sum_weighted Finset.univ (P a) (hp a))
    (fun a x => parity_of_agree (sum_agree Finset.univ _ _ (fun j => ha a j x)) (hf a x)) hh
  have heq : (∑ i : T, Real.log (12*K i)) =
      (k:ℝ)*N*(∑ j, Real.log (12*(1+(r j:ℝ)))) := by
    dsimp [T,K]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,nsmul_eq_mul]
    simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_div,heq] at hmain
  convert hmain using 1
  ring

end
end TensorLimits.Products
