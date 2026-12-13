import Zohre.Products

/-! Actual Laurent monomials for zeta, completed zeta and the two products. -/
open Complex
open scoped ComplexOrder
noncomputable section
namespace Zohre
open Laurent Families

def zg (n : ℕ) (g : Gr) : ℤ :=
  if n%2=0 then (n:ℤ)*g none else g (some ((n-3)/2))
def xg (n : ℕ) (g : Gr) := zg n g - ((n/2:ℕ):ℤ)*g none
def pg (n : ℕ) (g : Gr) := zg (n+1) g - zg n g
def wg (a b c : ℕ) (g : Gr) := xg a g + xg c g - 2*xg b g

lemma nat_grade (n : ℕ) (hn : n ≠ 0) : Grade (n:ℂ) (fun _ => 0) := by
  simpa using Grade.rat (n:ℚ) (by exact_mod_cast hn)

lemma z_grade (n : ℕ) (hn : 2 ≤ n) : Grade (riemannZeta (n:ℂ)) (zg n) := by
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2,by omega⟩
    let r : ℚ := (-1)^(k+1) * 2^(2*k-1) * bernoulli (2*k) / Nat.factorial (2*k)
    have he : riemannZeta ((2*k:ℕ):ℂ) = (r:ℂ)*(Real.pi:ℂ)^(2*k) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,riemannZeta_two_mul_nat (show k ≠ 0 by omega)]
      unfold r
      push_cast
      ring
    have hr : r ≠ 0 := by
      intro e
      have hz := (zpos _ hn).ne'
      rw [he,e,Rat.cast_zero,zero_mul] at hz
      exact hz rfl
    rw [he]
    exact ((Grade.rat r hr).mul ((Grade.gen none).pow (2*k))).change fun g => by
      simp [zg,h]
  · let k := (n-3)/2
    have eq : riemannZeta (n:ℂ) = x (some k) := by
      change riemannZeta (n:ℂ) = riemannZeta (2*(k:ℂ)+3)
      congr 1
      exact_mod_cast (show n=2*k+3 by unfold k; omega)
    rw [eq]
    exact (Grade.gen _).change fun g => by simp [zg,h,k]

lemma gamma_grade (m : ℕ) (hm : 1 ≤ m) :
    Grade (Gammaℝ (m:ℂ)) (fun g => -((m/2:ℕ):ℤ)*g none) := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=1
    · subst n; simpa [Gammaℝ_one] using Grade.rat 1 one_ne_zero
    by_cases h' : n=2
    · subst n; rw [Nat.cast_ofNat,gamma2]
      exact (Grade.gen none).inv.change fun g => by norm_num
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have hk : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Nat.cast_add,Nat.cast_ofNat,Gammaℝ_add_two hk]
    have two : Grade (2:ℂ) (fun _ => 0) := by simpa using nat_grade 2 (by decide)
    refine ((((ih k (by omega) (by omega)).mul (nat_grade k (by omega))).div two).div
      (Grade.gen none)).change fun g => ?_
    rw [show (k+2)/2=k/2+1 by omega]
    push_cast
    ring

lemma X_grade (n : ℕ) (hn : n ≠ 1) : Grade (X n) (xg n) := by
  by_cases h : n=0
  · subst n; have e : xg 0 = fun _ => 0 := by funext g; simp [xg,zg]
    simpa [e] using Grade.rat 1 one_ne_zero
  rw [X_eq (by rw [natCast_re];exact_mod_cast (show 1<n by omega))]
  have sub : Grade ((n:ℂ)-1) (fun _ => 0) := by
    simpa using Grade.rat ((n:ℚ)-1) (sub_ne_zero.mpr (by exact_mod_cast hn))
  refine ((((nat_grade n h).mul sub).mul (gamma_grade n (by omega))).mul
    (z_grade n (by omega))).change fun g => ?_
  unfold xg
  ring

lemma p_grade (n : ℕ) (hn : 2 ≤ n) : Grade (pr n : ℂ) (pg n) := by
  rw [pr_eq n hn,pval,← Nat.cast_succ]
  exact (z_grade (n+1) (by omega)).div (z_grade n hn)

variable {a b c n : ℕ}
lemma w_grade (h : Progression a b c n) : Grade (wr a b : ℂ) (wg a b c) := by
  have hb := h.mid
  have hc := h.bc
  rw [wr_eq h,wval]
  refine (((X_grade a (by exact_mod_cast h.skip)).mul (X_grade c (by omega))).div
    ((X_grade b (by omega)).pow 2)).change fun g => ?_
  simp [wg]

def wt : Gr
  | none => 2
  | some k => 2*(2*(k:ℤ)+3)-1

def axis (j : ℤ) : Gr
  | none => 0
  | some k => if 2*(k:ℤ)+3=j then 1 else 0

lemma zg_wt (m : ℕ) (hm : m ≠ 1) :
    zg m wt = if (m:ℤ)%2=0 then 2*(m:ℤ) else 2*(m:ℤ)-1 := by
  simp only [zg,wt]; split_ifs <;> omega

lemma xg_wt (m : ℕ) (hm : m ≠ 1) : xg m wt = (m:ℤ) := by
  rw [xg,zg_wt m hm,wt]; split_ifs <;> omega

lemma zg_axis (m : ℕ) (hm : m ≠ 1) (j : ℤ) : zg m (axis j) = symbol m j := by
  simp only [zg,axis,symbol,mul_zero]; split_ifs <;> omega

lemma xg_axis (m : ℕ) (hm : m ≠ 1) (j : ℤ) : xg m (axis j) = symbol m j := by
  simp only [xg,zg_axis m hm,axis,mul_zero,sub_zero]

lemma pg_wt (hn : 2 ≤ n) : pg n wt = pw n := by
  rw [pg,zg_wt _ (by omega),zg_wt _ (by omega),pw]
  split_ifs <;> omega

lemma pg_axis (hn : 2 ≤ n) (j : ℤ) : pg n (axis j) = po n j := by
  rw [pg,zg_axis _ (by omega),zg_axis _ (by omega),po,Nat.cast_add,Nat.cast_one]

lemma wg_wt (h : Progression a b c n) : wg a b c wt = (a:ℤ)+c-2*b := by
  have hb := h.mid
  have hc := h.bc
  rw [wg,xg_wt _ (by exact_mod_cast h.skip),xg_wt _ (by omega),xg_wt _ (by omega)]

lemma wg_axis (h : Progression a b c n) (j : ℤ) : wg a b c (axis j) = wo a b c j := by
  have hb := h.mid
  have hc := h.bc
  rw [wg,xg_axis _ (by exact_mod_cast h.skip),xg_axis _ (by omega),xg_axis _ (by omega),wo]

end Zohre
