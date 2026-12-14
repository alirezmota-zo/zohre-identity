import Geometry.Shapes
import Geometry.Extensions
import Geometry.Simultaneous

/-! Rounded words over all binary circuit shapes.  With a fixed shape the
input occurs only through two Boolean slots per gate. The resulting table
bound is uniform even when both depth and precision are unbounded. -/
namespace TensorLimits.Prediction
noncomputable section
open TensorLimits.Shapes TensorLimits.Records TensorLimits.Depth
open TensorLimits.GraphCount TensorLimits.Charge TensorLimits.Rounding
open Finset
open scoped Classical
variable {n s : ℕ}

def wireBits (n s : ℕ) := (n+s).log2+1
def head (n s : ℕ) := s*wireBits n s
def weight (n s b r : ℕ) :=
  head n s + min (s * (min b r + min s (bits r))) (2^(2*s))

theorem wire_count (n s : ℕ) :
    Fintype.card (Shape n s) ≤ 2^(4*head n s) := by
  have hn : n+s+1 ≤ 2^wireBits n s := Nat.lt_log2_self
  have h : 3*(n+s+1)^2 ≤ 2^(4*wireBits n s) := by
    apply le_trans (Nat.mul_le_mul (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left hn 2))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold wireBits; omega)
  simp only [Shape,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_option,Fintype.card_bool]
  rw [show 4*head n s = 4*wireBits n s*s by unfold head; ring,pow_mul 2 _ s]
  exact Nat.pow_le_pow_left h _

theorem size_le (n s : ℕ) : s ≤ head n s := by
  unfold head wireBits
  rw [Nat.mul_succ]
  omega

theorem floor_le (n s : ℕ) (hs : 0 < s) : n.log2 + 1 ≤ head n s := by
  have hl : n.log2 ≤ (n+s).log2 :=
    (Nat.le_log2 (by omega)).mpr (by
      by_cases hn : n = 0
      · subst n; simp; omega
      · exact (Nat.log2_self_le hn).trans (by omega))
  exact le_trans (Nat.succ_le_succ hl) (Nat.le_mul_of_pos_left _ hs)

def listed (C : Shape n s) (hs : 0 < s) (b r : ℕ) : Set (Input n → Bool) :=
  if h : Legal C hs then extensions (dag C hs h) (coeff C) (mask C) b r else ∅

theorem listed_mono (C : Shape n s) (hs : 0 < s) (b : ℕ) :
    Monotone (listed C hs b) := by
  intro r t h
  unfold listed
  split
  · rintro F ⟨x,hx,hf⟩
    refine ⟨x,?_,hf⟩
    intro a ha k hk
    exact le_trans (by omega) (hx a ha k hk)
  · exact Set.Subset.rfl

theorem effective (C : Shape n s) (hs : 0 < s) (b r : ℕ) :
    listed C hs b r ⊆ listed C hs (min b r) r := by
  unfold listed
  split
  · rename_i h
    let G := dag C hs h
    rintro F ⟨x,hx,hf⟩
    obtain ⟨P,z,hz,hp⟩ := represents_exists G x
    refine ⟨x,hx,fun a => ?_⟩
    obtain ⟨f,hc,hg,he⟩ := hf a
    exact ⟨f,hc,(masked_extension G P _ (odd_coeff C) x z hp hz b r hx P
      ⟨rfl,fun _ _ => ⟨Iff.rfl,rfl⟩⟩ (mask C a) f hc hg).1,he⟩
  · exact Set.Subset.rfl

def portBits (C : Shape n s) (a : Input n) : Port s → Bool :=
  fun i => mask C a (.inl i)

def junta (C : Shape n s) : Set (Input n → Bool) :=
  Set.range (fun f : (Port s → Bool) → Bool => fun a => f (portBits C a))

theorem listed_junta (C : Shape n s) (hs : 0 < s) (b r : ℕ) :
    listed C hs b r ⊆ junta C := by
  unfold listed
  split
  · rename_i hl
    rintro F ⟨x,_,hf⟩
    let G := dag C hs hl
    let z := fun y : Port s → Bool => fun a : Edge C =>
      match a with
      | .inl i => if y i then coeff C a else 0
      | .inr _ => coeff C a
    refine ⟨fun y => extension ((polynomial G (z y)).eval x),?_⟩
    funext a
    obtain ⟨f,hc,_,he⟩ := hf a
    have hz : z (portBits C a) = masked (coeff C) (mask C) a := by
      funext i
      cases i <;> rfl
    change extension ((polynomial G (z (portBits C a))).eval x) = F a
    rw [hz,polynomial_value G _ _ _ hc,he]
  · exact Set.empty_subset _

theorem junta_count (C : Shape n s) : (junta C).ncard ≤ 2^(2^(2*s)) := by
  let f := fun h : (Port s → Bool) → Bool => fun a => h (portBits C a)
  have he : junta C = f '' Set.univ := by simp [f,junta]
  rw [he]
  apply le_trans (Set.ncard_image_le (Set.toFinite _))
  simp [Set.ncard_univ,Nat.card_eq_fintype_card,Port,mul_comm]

theorem listed_count (C : Shape n s) (hs : 0 < s) (b r : ℕ) :
    (listed C hs b r).ncard ≤ 2^(71*(s+s*(min b r + min s (bits r)))) := by
  unfold listed
  split
  · rename_i h
    apply le_trans (extension_bound (dag C hs h) _ (odd_coeff C) _ _ _)
    apply Nat.pow_le_pow_right (by decide)
    simp only [listBits,Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      show 5*s-s*2 = 3*s by omega]
    rcases le_total s (bits r) with hsr|hsr
    · rw [min_eq_left hsr]
      apply le_trans (min_le_left _ _)
      ring_nf; omega
    · rw [min_eq_right hsr]
      apply le_trans (min_le_right _ _)
      ring_nf; omega

  · simp

def oneShape (C : Shape n s) (hs : 0 < s) (W : ℕ) : Set (Input n → Bool) :=
  {F | ∃ b r, weight n s b r ≤ W ∧ F ∈ listed C hs b r}

theorem one_shape_count (C : Shape n s) (hs : 0 < s) (W : ℕ) :
    (oneShape C hs W).ncard ≤ 2^(72*W) := by
  by_cases h : 2^(2*s) ≤ W
  · have hj : oneShape C hs W ⊆ junta C := by
      rintro F ⟨b,r,_,hf⟩
      exact listed_junta C hs b r hf
    exact (Set.ncard_le_ncard hj).trans ((junta_count C).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  let good := fun e (r : ℕ) => head n s + s*(e+min s (bits r)) ≤ W
  let U := fun e => {F | ∃ r, good e r ∧ F ∈ listed C hs e r}
  have hu (e : ℕ) (_ : e ∈ range (W+1)) : (U e).ncard ≤ 2^(71*W) := by
    apply Trade.nested (listed C hs e) (listed_mono C hs e)
    intro r hr
    apply le_trans (listed_count C hs _ _)
    unfold good at hr
    apply Nat.pow_le_pow_right (by decide)
    have hm := Nat.mul_le_mul_left s (Nat.add_le_add_right (min_le_left e r) (min s (bits r)))
    have := size_le n s
    omega
  have sub : oneShape C hs W ⊆ {F | ∃ e ∈ range (W+1), F ∈ U e} := by
    rintro F ⟨b,r,hw,hf⟩
    unfold weight at hw
    have ha : good (min b r) r := by unfold good; omega
    have he : min b r ≤ W := by
      have := Nat.le_mul_of_pos_left (min b r + min s (bits r)) hs
      unfold good at ha
      omega
    exact ⟨min b r,mem_range.mpr (by omega),r,ha,effective C hs b r hf⟩
  apply le_trans (Set.ncard_le_ncard sub)
  apply le_trans (Products.union_bound _ _ U hu)
  rw [card_range]
  apply le_trans (Nat.mul_le_mul_right _ (show W+1 ≤ 2^W from Nat.lt_two_pow_self))
  rw [← pow_add,show W+71*W=72*W by omega]

def bySize (n s W : ℕ) : Set (Input n → Bool) :=
  if hs : 0 < s then {F | ∃ C : Shape n s, F ∈ oneShape C hs W} else ∅

theorem by_size_count (n s W : ℕ) : (bySize n s W).ncard ≤ 2^(76*W) := by
  unfold bySize
  split
  · rename_i hs
    by_cases ht : head n s ≤ W
    · have h := Products.union_bound (2^(72*W)) univ (fun C : Shape n s => oneShape C hs W)
        (fun C _ => one_shape_count C hs W)
      simp only [mem_univ,true_and,card_univ] at h
      apply le_trans h
      apply le_trans (Nat.mul_le_mul_right _ (wire_count n s))
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have he : {F | ∃ C : Shape n s, F ∈ oneShape C hs W} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro F ⟨C,b,r,h,_⟩
        unfold weight at h
        exact ht ((Nat.le_add_right _ _).trans h)
      simp [he]
  · simp

def predictions (n W : ℕ) := {F | ∃ s ∈ range (W+1), F ∈ bySize n s W}

theorem prediction_count (n W : ℕ) : (predictions n W).ncard ≤ 2^(77*W) := by
  have h := Products.union_bound (2^(76*W)) (range (W+1)) (fun s => bySize n s W)
    (fun s _ => by_size_count _ _ _)
  apply h.trans
  rw [card_range]
  apply le_trans (Nat.mul_le_mul_right _ (show W+1 ≤ 2^W from Nat.lt_two_pow_self))
  rw [← pow_add,show W+76*W=77*W by omega]
end
end TensorLimits.Prediction
