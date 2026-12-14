import Geometry.RatioModules
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Projected modules are closed under integer linear combinations.
The perturbation parameter for their construction can be chosen once
for all masks and observed columns at a given prime. -/
namespace TensorLimits.MaskSum
open TensorLimits.LocalRatios TensorLimits.RatioEncoding
open Finset

variable {r s p a : ℕ} {J : Type} [Fintype J]

omit [Fintype J] in
private theorem local_sum (hp : p.Prime) (f : J → ℚ)
    (hf : ∀ j, Integral p (f j)) (S : Finset J) : Integral p (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Integral.zero (local_prime hp)
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (hf i).add (local_prime hp) ih

/-- Integer combinations of representatives stay in the projected module. -/
theorem weighted (hp : p.Prime)
    (A : Matrix (Fin r) (Fin s) ℚ) (I : Finset (Fin r)) (v : J → ↥I → ℤ)
    (hv : ∀ j, RatioModules.projected p a A I (fun i => (v j i : ℚ)))
    (c : J → ℤ) :
    RatioModules.projected p a A I (fun i => ((∑ j, c j * v j i : ℤ) : ℚ)) := by
  classical
  unfold RatioModules.projected InModule at hv
  choose y hy hi he using hv
  unfold RatioPivot.proj at hy
  choose x hx using hy
  have hl := local_prime hp
  refine ⟨fun i => ∑ j, (c j : ℚ) * y j i,⟨fun k => ∑ j, (c j : ℚ)*x j k,?_⟩,?_,?_⟩
  · intro i
    simp only [hx,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => sum_congr rfl (fun j _ => mul_left_comm _ _ _))
  · intro i
    exact local_sum hp _ (fun j => (Integral.int hl (c j)).mul hl (hi j i)) _
  · intro i
    have h (j : J) := he j i
    unfold Cong at h
    choose t ht hte using h
    refine ⟨∑ j, (c j : ℚ) * t j,
      local_sum hp _ (fun j => (Integral.int hl (c j)).mul hl (ht j)) _,?_⟩
    simp only [Int.cast_sum,Int.cast_mul,← sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sub,hte,mul_left_comm]


private theorem poly_multiple (hp : p.Prime) (a : ℕ) (f : Polynomial ℚ) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ t : ℕ, Cong p a (f.eval ((k:ℚ)*t)) (f.eval 0) := by
  have hl := local_prime hp
  induction f using Polynomial.induction_on' with
  | add f g ih jh =>
    obtain ⟨m,hm,hu⟩ := ih
    obtain ⟨n,hn,hv⟩ := jh
    refine ⟨m*n,mul_ne_zero hm hn,?_⟩
    intro t
    obtain ⟨u,hiu,heu⟩ := hu (n*t)
    obtain ⟨v,hiv,hev⟩ := hv (m*t)
    rw [Nat.cast_mul,← mul_assoc] at heu hev
    rw [mul_comm (n:ℚ) m] at hev
    refine ⟨u+v,hiu.add hl hiv,?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_add,Nat.cast_mul,add_sub_add_comm,heu,hev,mul_add]
  | monomial n c =>
    cases n with
    | zero =>
      refine ⟨1,one_ne_zero,fun t => ?_⟩
      simp only [Polynomial.eval_monomial,pow_zero]
      exact Cong.refl hl _ _
    | succ n =>
      let k := c.den*p^a
      refine ⟨k,mul_ne_zero c.den_nz (pow_ne_zero _ hp.ne_zero),?_⟩
      intro t
      let w : ℚ := (k:ℚ)*t
      have hw : Integral p w := (Integral.nat hl k).mul hl (Integral.nat hl t)
      have hc : c * (c.den:ℚ) = (c.num:ℚ) := by
        exact (div_eq_iff (Nat.cast_ne_zero.mpr c.den_nz)).mp (Rat.num_div_den c) |>.symm
      refine ⟨(c.num:ℚ)*t*w^n,
        ((Integral.int hl c.num).mul hl (Integral.nat hl t)).mul hl (hw.pow hl n),?_⟩
      rw [Polynomial.eval_monomial,Polynomial.eval_monomial,zero_pow (Nat.succ_ne_zero n),
          mul_zero,sub_zero,pow_succ',← mul_assoc]
      have he : c * w = ((p : ℤ):ℚ)^a*((c.num:ℚ)*t) := by
        unfold w k
        rw [Nat.cast_mul,Nat.cast_pow,Int.cast_natCast,← mul_assoc,← mul_assoc,hc,
          mul_comm (c.num:ℚ),mul_assoc]
      rw [he,mul_assoc]

/-- A single rational specialization outside any finite exceptional set
realizes all observed columns modulo the chosen prime power. We choose
the parameter to be an integer multiple of the common denominators and
the prime powers needed by the nonconstant monomials. -/
theorem specialize (hp : p.Prime)
    (A : ℚ → Matrix (Fin r) (Fin s) ℚ) (I : J → Finset (Fin r))
    (v : (j : J) → ↥(I j) → ℤ) (f : (j : J) → ↥(I j) → Polynomial ℚ)
    (h0 : ∀ j i, (f j i).eval 0 = (v j i : ℚ)) (bad : Finset ℚ)
    (h : ∀ z, z ∉ bad → ∀ j, RatioPivot.proj (A z) (I j) (fun i => (f j i).eval z)) :
    ∃ z, z ∉ bad ∧ ∀ j, RatioModules.projected p a (A z) (I j) (fun i => (v j i : ℚ)) := by
  classical
  choose k hk he using fun j i => poly_multiple hp a (f j i)
  let B (j : J) := ∏ i, k j i
  let K := ∏ j, B j
  have hn : K ≠ 0 := prod_ne_zero_iff.mpr fun j _ =>
    prod_ne_zero_iff.mpr fun i _ => hk j i
  have hi : Function.Injective (fun t : ℕ => (K:ℚ)*t) := by
    intro u v huv
    exact Nat.cast_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (K:ℚ) ≠ 0) huv)
  obtain ⟨z,⟨t,ht⟩,hz⟩ := (Set.infinite_range_of_injective hi).exists_notMem_finset bad
  refine ⟨z,hz,?_⟩
  intro j
  have hc (i : ↥(I j)) : Cong p a ((f j i).eval z) (v j i : ℚ) := by
    have hd : k j i ∣ K := dvd_trans (dvd_prod_of_mem (k j) (mem_univ i))
      (dvd_prod_of_mem B (mem_univ j))
    obtain ⟨d,hd⟩ := hd
    have hg : z = (k j i : ℚ)*(↑(d*t : ℕ) : ℚ) := by
      rw [← ht]
      dsimp only
      rw [hd,Nat.cast_mul,Nat.cast_mul,mul_assoc]
    rw [hg,← h0]
    exact he j i (d*t)
  refine ⟨_,h z hz j,?_,hc⟩
  intro i
  obtain ⟨u,hu,heu⟩ := hc i
  rw [sub_eq_iff_eq_add.mp heu]
  have hl := local_prime hp
  exact (((Integral.int hl (p:ℤ)).pow hl a).mul hl hu).add hl (Integral.int hl _)

end TensorLimits.MaskSum
