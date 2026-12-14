import Binary.Precision

/-!
# Precision normalised by the accuracy exponent

For h = q + kn we compare M(1 + b/h) with N. Every bound is given
after multiplication by positive integers so it can be used without
coercions or division. The upper construction applies to every table.
The lower bound uses invertibility over the field of two elements.
-/

namespace Discovery.Binary

/-- Sharper control of the constants in the explicit prime construction. -/
theorem normalized_schedule {N n d M q : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M ≤ N) :
    let h := q+(d+1)*n
    M*(h + precision N n d q M) ≤ (8*d+3)*N*h := by
  intro h
  let t := h+q+2
  have hb := (block_bounds hm hM).2.1
  have hh : q + d + 1 ≤ h := by
    dsimp only [h]
    linarith only [Nat.mul_le_mul_left (d+1) hn]
  have hp : 0 ≤ (4*(d:ℤ)-1)*(d-1) := by
    have hd' : (1:ℤ) ≤ d := by exact_mod_cast hd
    exact mul_nonneg (by omega) (by omega)
  have hd2 : 5*d ≤ 4*d*d + 1 := by
    have : 5*(d:ℤ) ≤ 4*d*d + 1 := by linarith only [hp]
    exact_mod_cast this
  have hc : 2*h+1 + 2*(2*t+1)*d ≤ (8*d+3)*h := by
    dsimp only [t]
    linarith only [Nat.mul_le_mul_left (4*d+1) hh, hd2, hq]
  change M*(h+(h+1+(2*t+1)*blockLength N M*d)) ≤ _
  calc
    _ = (2*h+1)*M + (2*t+1)*(blockLength N M*M)*d := by ring
    _ ≤ (2*h+1)*N + (2*t+1)*(2*N)*d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hM)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb))
    _ = (2*h+1 + 2*(2*t+1)*d)*N := by ring
    _ ≤ (8*d+3)*h*N := Nat.mul_le_mul_right N hc
    _ = _ := by ring

/-- The minimum satisfies M(1 + b/h) ≤ (8k − 5)N for any binary table. -/
theorem normalized_upper {N k n q M : ℕ} (A : Table N) (hN : N ≤ 2^n)
    (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 1 ≤ M) (hM : M ≤ N) :
    let h := q+k*n
    M*(h + bMin A k n q M) ≤ (8*k-5)*N*h := by
  intro h
  obtain ⟨hw,_⟩ := construction A hN hn (by omega : 1 ≤ k-1) hq hm hM
  have hp : precision N n (k-1) q M ∈ feasibleBits A k n q M := hw
  have hle := (minimum_upper A hN hk hn hq hm hM).1.2 hp
  apply le_trans (Nat.mul_le_mul_left M (Nat.add_le_add_left hle h))
  have hu := normalized_schedule hn (by omega : 1 ≤ k-1) hq hm hM
  dsimp only at hu
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), show 8*(k-1)+3 = 8*k-5 by omega] at hu
  exact hu

/-- For any witness with M ≤ N the normalized budget is at least
N − (N−M)/(2k). The statement includes M = N. -/
theorem normalized_lower {N k n q M b : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hN : N ≤ 2^n) (hk : 2 ≤ k) (hq : 1 ≤ q) (hM : M ≤ N)
    (hw : Wireless A n (k-1) M b q) :
    let h := q+k*n
    ((2*k-1)*N + M)*h ≤ 2*k*M*(h+b) := by
  intro h
  have hc := finite_converse A ha hN (by omega : 1 ≤ k-1) hq hw
  rw [show 2*(k-1)+1 = 2*k-1 by omega] at hc
  have hl : (2*k-1)*h ≤ k*(2*q+(2*k-1)*n) := by
    dsimp only [h]
    linarith only [Nat.mul_le_mul_right q (Nat.sub_le (2*k) 1)]
  have hs : (2*k-1)*h*(N-M) ≤ k*(2*(b*M)) := by
    apply le_trans (Nat.mul_le_mul_right (N-M) hl)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left k hc
  have hd : (2*k-1)*N+M = (2*k-1)*(N-M)+2*k*M := by
    have he : N-M+M = N := Nat.sub_add_cancel hM
    have h1 : 2*k-1+1 = 2*k := by omega
    linarith only [congrArg ((2*k-1) * ·) he, congrArg (· * M) h1]
  rw [hd]
  linarith only [hs]

/-- Both sharper constants, at the actual minimum. -/
theorem normalized_window {N k n q M : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hN : N ≤ 2^n) (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hm : 1 ≤ M) (hM : M ≤ N) :
    let h := q+k*n
    let b := bMin A k n q M
    ((2*k-1)*N + M)*h ≤ 2*k*M*(h+b) ∧ M*(h+b) ≤ (8*k-5)*N*h := by
  exact ⟨normalized_lower A ha hN hk hq hM (minimum_upper A hN hk hn hq hm hM).1.1,
    normalized_upper A hN hk hn hq hm hM⟩

/-- In standard units, 3N/4 ≤ M(1 + b/h) ≤ 8kN. -/
theorem normalized_uniform {N k n q M : ℕ} (A : Table N) (ha : A.det ≠ 0)
    (hN : N ≤ 2^n) (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hm : 1 ≤ M) (hM : M ≤ N) :
    let h := q+k*n
    let b := bMin A k n q M
    3*N*h ≤ 4*M*(h+b) ∧ M*(h+b) ≤ 8*k*N*h := by
  intro h b
  obtain ⟨hl,hu⟩ := normalized_window A ha hN hk hn hq hm hM
  constructor
  · have hb : 3*k ≤ 2*(2*k-1) := by omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
    change ((2*k-1)*N + M)*h ≤ 2*k*M*(h+b) at hl
    linarith only [hl, Nat.mul_le_mul_right (N*h) hb, Nat.zero_le (M*h)]
  · exact le_trans hu (Nat.mul_le_mul_right h
      (Nat.mul_le_mul_right N (Nat.sub_le (8*k) 5)))

end Discovery.Binary
