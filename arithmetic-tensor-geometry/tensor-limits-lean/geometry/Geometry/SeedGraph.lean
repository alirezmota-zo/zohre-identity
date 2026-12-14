import Geometry.FixedGraph
import TensorLimits.Construction

/-! Row selection, a chain of quadratic seed iterates and column
selection as a single finite arithmetic graph. Columns are indexed by
0, …, N, so the graph has R parameter leaves and N+2 other vertices.
The analysis of the unmasked expansion permits distinct leaves in every
occurrence of an iterated child. -/
namespace TensorLimits.SeedGraph
noncomputable section
open TensorLimits.Depth TensorLimits.Records TensorLimits.GraphCount
open Finset
open scoped Classical

variable {R N D S r d : ℕ} {w u : ℤ}

abbrev Edge (R N : ℕ) := Fin R ⊕ ((Fin N × Bool) ⊕ Fin (N+1))
abbrev Vertex (R N : ℕ) := Fin (R+(N+1)+1)

def param (N : ℕ) (i : Fin R) : Vertex R N := ⟨i,by omega⟩
def col (R : ℕ) (j : Fin (N+1)) : Vertex R N := ⟨R+j.val,by omega⟩
def root (R N : ℕ) : Vertex R N := ⟨R+(N+1),by omega⟩

def graph (R N d : ℕ) : Graph (Vertex R N) (Edge R N) (Fin R) where
  root := root R N
  leaf := param N
  src
    | .inl _ => col R 0
    | .inr (.inl (j,_)) => col R j.succ
    | .inr (.inr _) => root R N
  kids
    | .inl i => [param N i]
    | .inr (.inl (j,false)) => [col R j.castSucc]
    | .inr (.inl (j,true)) => [col R j.castSucc,col R j.castSucc]
    | .inr (.inr j) => [col R j]
  coeff
    | .inr (.inl _) => -(d:ℤ)
    | _ => 0
  arity := by
    rintro (i | (⟨j, _ | _⟩ | j)) <;> simp

def dag (R N d : ℕ) : DAG (graph R N d) where
  vars := univ.toList
  edges := univ.toList
  all_vars := by simp
  all_edges := by simp
  rank := Fin.val
  decreases := by
    rintro (i | (⟨j, _ | _⟩ | j)) v h <;>
      simp [graph] at h <;> subst v <;> simp [graph,param,col,root] ; omega
  exclusive := by
    rintro ((i | (⟨j,b⟩ | j)) | i) k h <;>
      have he := congrArg Fin.val h <;>
      simp [node,graph,param,col,root] at he ⊢ <;> omega

def coeff (u : ℤ) : Edge R N → ℚ
  | .inr (.inl (_,false)) => -(u:ℚ)⁻¹
  | .inr (.inl (_,true)) => (u:ℚ)⁻¹
  | _ => 1

def mask (x : Fin D) : Edge R N → Bool
  | .inl i => decide (x.val / (N+1) = i.val)
  | .inr (.inl _) => true
  | .inr (.inr j) => decide (x.val % (N+1) = j.val)

def cost (d : ℕ) (v : Vertex R N) := d * Seeds.height (min (v.val - R) N)
def toll (d : ℕ) : Edge R N → ℕ
  | .inr (.inl _) => d
  | _ => 0

theorem unit_coeff (hu : u%2 = 1) (e : Edge R N) : Valuation (coeff u e) 0 := by
  have hu0 : (u : ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have odd (t : ℤ) (ht : t%2 = 1) : Valuation ((t:ℚ)/(u:ℚ)) 0 := by
    let v := (t-u)/2
    have hv : 2*v = t-u := by unfold v; omega
    refine ⟨(v:ℚ)/u,⟨v,u,hu,div_mul_cancel₀ _ hu0⟩,?_⟩
    have he : (2:ℚ)*v = t-u := by exact_mod_cast hv
    rw [zpow_zero,one_mul,← mul_div_assoc,he]
    field_simp
    ring
  have h1 : Valuation 1 0 := ⟨0,Local.zero,by norm_num⟩
  rcases e with i | (⟨j,_|_⟩ | j)
  · exact h1
  · simpa [coeff,div_eq_mul_inv] using odd (-1) (by decide)
  · simpa [coeff] using odd 1 (by decide)
  · exact h1

theorem unit_local {q : ℚ} (h : Valuation q 0) : Local q := by
  obtain ⟨t,ht,h⟩ := h
  rw [h,zpow_zero,one_mul]
  exact Local.one.add (Local.two.mul ht)

theorem scaled_edge (hu : u%2 = 1) (d : ℕ) (x : Fin R → ℚ) (e : Edge R N) :
    Local ((2:ℚ)^(toll d e) * atomValue (graph R N d) (coeff u) x (.inl e)) := by
  have h : (graph R N d).coeff e = -(toll d e:ℤ) := by
    rcases e with i | (⟨j,b⟩ | j) <;> simp [graph,toll]
  rw [atomValue,h,zpow_neg,zpow_natCast,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
  exact unit_local (unit_coeff hu e)

theorem scaled_mul {a b c : ℕ} {x y : ℚ}
    (h : a + b ≤ c) (hx : Local ((2:ℚ)^a*x)) (hy : Local ((2:ℚ)^b*y)) :
    Local ((2:ℚ)^c*(x*y)) := by
  have he := (Local.two.pow (c-(a+b))).mul (hx.mul hy)
  rw [mul_mul_mul_comm ((2:ℚ)^a),← pow_add,← mul_assoc,← pow_add,Nat.sub_add_cancel h] at he
  exact he

theorem cost_param (i : Fin R) :
    cost d (param N i) = 0 := by simp [cost,param,Nat.sub_eq_zero_of_le i.isLt.le,Seeds.height]

theorem cost_col (j : Fin (N+1)) :
    cost d (col R j) = d*Seeds.height j.val := by
  simp [cost,col,min_eq_left (show j.val ≤ N by omega)]

theorem cost_root : cost d (root R N) = d*Seeds.height N := by simp [cost,root]

theorem toll_unary (e : Edge R N) (v : Vertex R N)
    (h : (graph R N d).kids e = [v]) :
    toll d e + cost d v ≤ cost d ((graph R N d).src e) := by
  rcases e with i | (⟨j,_|_⟩ | j) <;> simp [graph] at h <;> subst v
  · simp [toll,graph,cost_param]
  · simp only [toll,graph,cost_col,Fin.val_castSucc,Fin.val_succ,Seeds.height_succ,mul_add,mul_one]
    omega
  · simp only [toll,graph,cost_col,cost_root,zero_add]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide) (show j.val ≤ N by omega)) _)

theorem toll_binary (e : Edge R N) (v z : Vertex R N)
    (h : (graph R N d).kids e = [v,z]) :
    toll d e + (cost d v + cost d z) ≤ cost d ((graph R N d).src e) := by
  rcases e with i | (⟨j,_|_⟩ | j) <;> simp [graph] at h
  obtain ⟨rfl,rfl⟩ := h
  simp only [toll,graph,cost_col,Fin.val_castSucc,Fin.val_succ,Seeds.height_succ,mul_add,mul_one]
  omega

theorem scaled_tree (hu : u%2 = 1) (x : Fin R → ℚ) (hx : ∀ i, Local (x i))
    {v : Vertex R N} {s : Tree (Edge R N) (Fin R)} (h : Good (graph R N d) v s) :
    Local ((2:ℚ)^(cost d v) * product (atomValue (graph R N d) (coeff u) x) s) := by
  induction h with
  | input i => simp [product,atomValue,graph,cost_param,hx]
  | const e he => rcases e with i | (⟨j,_|_⟩ | j) <;> simp [graph] at he
  | unary e he _ ih =>
    rw [product]
    exact scaled_mul (toll_unary e _ he) (scaled_edge hu d x e) ih
  | binary e he _ _ ih jh =>
    rw [product,product_append]
    exact scaled_mul (toll_binary e _ _ he) (scaled_edge hu d x e) (scaled_mul (le_refl _) ih jh)

theorem depth (hu : u%2 = 1) (x : Fin R → ℚ) (hx : ∀ i, Local (x i))
    (hr : ∀ j : ℕ, j < N+1 → ∀ p : Seeds.Tree j, d*p.den ≤ r) :
    AtDepth (graph R N d) (coeff u) x r := by
  intro s hs n hn
  have hl := Construction.valuation_bound hn (scaled_tree hu x hx hs)
  have hm := hr N (by omega) (Seeds.full N)
  rw [Seeds.full_den] at hm
  change -((cost d (root R N)):ℤ) ≤ n at hl
  rw [cost_root] at hl
  omega

private theorem filtered {α β : Type} [Fintype α] (q : α → β) (p : β → Bool)
    (k : β → ℚ) :
    Depth.sum k ((univ.toList.map q).filter p) = ∑ i, if p (q i) then k (q i) else 0 := by
  have hx (l : List α) : Depth.sum k ((l.map q).filter p) =
      (l.map (fun i => if p (q i) then k (q i) else 0)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => cases h : p (q i) <;> simp [h,Depth.sum,ih]
  rw [hx,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]

variable {x : Fin D} {θ : Fin R → ℚ} {f : Vertex R N → ℚ}

theorem step_eq (hwu : w = 2^d*u)
    (hf : Circuit (dag R N d) (masked (coeff u) mask x) θ f) (v : Vertex R N) :
    f v = (∑ i : Fin R, if param N i = v then θ i else 0) +
      ((∑ i : Fin R, if col R (0 : Fin (N+1)) = v then
            (if x.val/(N+1) = i.val then f (param N i) else 0) else 0) +
      ((∑ j : Fin N, if col R j.succ = v then
          (f (col R j.castSucc)*(f (col R j.castSucc)-1))/(w:ℚ) else 0) +
       ∑ j : Fin (N+1), if root R N = v then
          (if x.val%(N+1) = j.val then f (col R j) else 0) else 0)) := by
  rw [hf v,step,choices,List.filter_append,Depth.sum_append]
  simp only [dag]
  rw [filtered,filtered,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [atomValue,children,node,graph,product,mul_one,decide_eq_true_eq,zpow_zero]
  congr 1
  apply congrArg₂ (·+·)
  · simp [masked,mask,coeff,ite_mul]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro j _
    simp only [Fintype.sum_bool,masked,mask,coeff,if_true,product,mul_one]
    split
    · rw [hwu,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,zpow_neg,zpow_natCast,
        div_eq_mul_inv,mul_inv_rev]
      ring
    · simp
  · simp [masked,mask,coeff,ite_mul]

theorem param_ne_col (i : Fin R) (j : Fin (N+1)) : param N i ≠ col R j := by
  simp [param,col,Fin.ext_iff]; omega

theorem param_ne_root (i : Fin R) : param N i ≠ root R N := by
  simp [param,root,Fin.ext_iff]; omega

theorem col_ne_root (j : Fin (N+1)) : col R j ≠ root R N := by
  simp [col,root,Fin.ext_iff]; omega

theorem param_inj : Function.Injective (@param R N) := fun _ _ h =>
  by have he := congrArg Fin.val h; exact Fin.ext he

theorem col_inj : Function.Injective (@col N R) := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem param_value (hwu : w = 2^d*u)
    (hf : Circuit (dag R N d) (masked (coeff u) mask x) θ f) (i : Fin R) :
    f (param N i) = θ i := by
  rw [step_eq hwu hf (param N i)]
  simp [param_inj.eq_iff,(param_ne_col i _).symm,(param_ne_root i).symm]

theorem first_value (hwu : w = 2^d*u)
    (hf : Circuit (dag R N d) (masked (coeff u) mask x) θ f) :
    f (col R (0 : Fin (N+1))) = ∑ i : Fin R,
      if x.val/(N+1) = i.val then θ i else 0 := by
  rw [step_eq hwu hf (col R (0 : Fin (N+1)))]
  simp [param_ne_col,col_inj.eq_iff,(col_ne_root _).symm,param_value hwu hf]

theorem next_value (hwu : w = 2^d*u)
    (hf : Circuit (dag R N d) (masked (coeff u) mask x) θ f) (j : Fin N) :
    f (col R j.succ) = f (col R j.castSucc)*(f (col R j.castSucc)-1)/(w:ℚ) := by
  rw [step_eq hwu hf (col R j.succ)]
  simp [param_ne_col,col_inj.eq_iff,(col_ne_root _).symm,(Fin.succ_ne_zero j).symm]

theorem root_value (hwu : w = 2^d*u)
    (hf : Circuit (dag R N d) (masked (coeff u) mask x) θ f) :
    f (root R N) = ∑ j : Fin (N+1), if x.val%(N+1) = j.val then f (col R j) else 0 := by
  rw [step_eq hwu hf (root R N)]
  simp [param_ne_root,col_ne_root]

theorem sum_select (J k : ℕ) (a : ℕ → ℤ) :
    (∑ i : Fin J, if k = i.val then (a i.val:ℚ) else 0) = (Seeds.masked k a J : ℚ) := by
  rw [Seeds.masked_eq]
  by_cases hk : k < J
  · rw [if_pos hk,sum_eq_single (⟨k,hk⟩ : Fin J)]
    · simp
    · intro i _ hi
      rw [if_neg (show k ≠ i.val from fun h => hi (Fin.ext h.symm))]
    · simp
  · rw [if_neg hk,Int.cast_zero]
    exact sum_eq_zero fun i _ => if_neg (by omega)

theorem trace_value (hw : 2 ≤ w) (hwu : w = 2^d*u) (a : ℕ → ℤ)
    (hf : Circuit (dag R N d) (masked (coeff u) mask x) (fun i => a i.val) f)
    (hstep : ∀ j, j < N+1 →
      let t := Seeds.inputSeed R (N+1) a x.val
      Seeds.trace w t j * (Seeds.trace w t j-1) = w * Seeds.trace w t (j+1))
    (j : Fin (N+1)) :
    f (col R j) = (Seeds.trace w (Seeds.inputSeed R (N+1) a x.val) j.val : ℚ) := by
  induction j using Fin.induction with
  | zero =>
    rw [first_value hwu hf]
    exact sum_select R _ a
  | succ j ih =>
    rw [next_value hwu hf j,ih,Fin.val_succ,Fin.val_castSucc]
    have he := hstep j.val (by omega)
    dsimp only at he
    have hw0 : (w:ℚ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
    apply (div_eq_iff hw0).mpr
    rw [mul_comm _ (w:ℚ)]
    exact_mod_cast he

theorem output_value (hw : 2 ≤ w) (hwu : w = 2^d*u) (a : ℕ → ℤ)
    (hf : Circuit (dag R N d) (masked (coeff u) mask x) (fun i => a i.val) f)
    (hstep : ∀ j, j < N+1 →
      let t := Seeds.inputSeed R (N+1) a x.val
      Seeds.trace w t j * (Seeds.trace w t j-1) = w * Seeds.trace w t (j+1)) :
    f (graph R N d).root = (Seeds.output w R (N+1) a x.val : ℚ) := by
  change f (root R N) = _
  rw [root_value hwu hf,Seeds.output,← sum_select]
  simp only [trace_value hw hwu a hf hstep]

/-- Every entry, including positions outside the array, has an integral
output. The graph and mask stay fixed across all labellings. -/
theorem integral (R N D : ℕ) (hw : 2 ≤ w) (hu : u%2 = 1) (hwu : w = 2^d*u)
    (hr : ∀ j : ℕ, j < N+1 → ∀ p : Seeds.Tree j, d*p.den ≤ r) (t : ℕ → Bool) :
    ∃ θ : Fin R → ℚ, AtDepth (graph R N d) (coeff u) θ r ∧
      ∀ x : Fin D, ∃ f, Circuit (dag R N d) (masked (coeff u) mask x) θ f ∧
        ∃ z : ℤ, f (graph R N d).root = (z : ℚ) ∧
          z % w = Seeds.bit (if x.val < R*(N+1) then t x.val else false) := by
  obtain ⟨a,_,ha,hoff,hstep⟩ := Seeds.masked_table hw R (N+1) (by omega) t
  let θ := fun i : Fin R => (a i.val : ℚ)
  refine ⟨θ,depth hu θ (fun i => Local.int _) hr,?_⟩
  intro x
  obtain ⟨f,hf⟩ := circuit_exists (dag R N d) (masked (coeff u) mask x) θ
  refine ⟨f,hf,_,output_value hw hwu a hf (hstep x.val),?_⟩
  by_cases h : x.val < R*(N+1)
  · rw [if_pos h,ha _ h]
  · rw [if_neg h,hoff _ (by omega)]
    simp [Seeds.bit]

end
end TensorLimits.SeedGraph
