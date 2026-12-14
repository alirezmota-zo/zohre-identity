import Std

/-!
The finite obstruction in Section 4, with all rational coordinates represented
by integer numerators over a common positive denominator Q.
-/
namespace TensorLimits.Obstruction

abbrev Vec := Nat → Int
abbrev Form := List (Int × List Nat)

def mult (c : Int) (x : Vec) : Vec := fun i => c * x i
def plus (x y : Vec) : Vec := fun i => x i + y i

/-- Coefficient of t^k in a monomial on the line x+t y. -/
def line (x y : Vec) : List Nat → Nat → Int
 | [], k => if k = 0 then 1 else 0
 | i::u, 0 => x i * line x y u 0
 | i::u, k+1 => x i * line x y u (k+1) + y i * line x y u k

def coeff (x y : Vec) : Form → Nat → Int
 | [], _ => 0
 | (c,u)::f, k => c * line x y u k + coeff x y f k

def eval (f : Form) (x : Vec) := coeff x x f 0
def hom (d : Nat) (f : Form) : Prop := ∀ t ∈ f, t.2.length = d

def series (n : Nat) (a : Nat → Int) : Int :=
 match n with
 | 0 => 0
 | k+1 => series k a + a k

theorem series_add (n : Nat) (a b : Nat → Int) :
  series n (fun i => a i + b i) = series n a + series n b := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, ih, series, series]; grind

theorem series_mul (n : Nat) (c : Int) (a : Nat → Int) :
  series n (fun i => c * a i) = c * series n a := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, ih, series, Int.mul_add]

theorem series_zero {n : Nat} {a : Nat → Int} (h : ∀ k < n, a k = 0) : series n a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series, ih (by intros; apply h; omega), h n (by omega), Int.add_zero]

theorem series_split {s n : Nat} (h : s ≤ n) {a : Nat → Int}
    (h₀ : ∀ k, s ≤ k → k < n → a k = 0) : series n a = series s a := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero h; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | he
    · rfl
    · rw [series, h₀ n (by omega) (by omega), Int.add_zero]
      exact ih (by omega) (by intros; apply h₀ <;> omega)

theorem line_large (x y : Vec) (u : List Nat) (k : Nat) (h : u.length < k) :
    line x y u k = 0 := by
  induction u generalizing k with
  | nil => simp [line]; omega
  | cons i u ih =>
    simp only [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k => simp [line, ih k (by omega), ih (k+1) (by omega)]

theorem series_line_aux (x y : Vec) (i : Nat) (u : List Nat) (n : Nat) :
    series (n+1) (line x y (i::u)) =
       x i * series (n+1) (line x y u) + y i * series n (line x y u) := by
  induction n with
  | zero => simp [series,line]
  | succ n ih =>
    rw [series, ih, line]; simp only [series]
    grind

theorem line_zero (x y z : Vec) (u : List Nat) : line x y u 0 = line x z u 0 := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [line, ih]

theorem series_line (x y : Vec) (u : List Nat) (n : Nat) (h : u.length ≤ n) :
    series (n+1) (line x y u) = line (plus x y) (plus x y) u 0 := by
  induction u generalizing n with
  | nil =>
    have e : series (n+1) (line x y []) = series 1 (line x y []) :=
      series_split (by omega) (by intro k hk _; exact line_large _ _ _ _ (by simpa using hk))
    rw [e]; simp [series, line]
  | cons i u ih =>
    simp only [List.length_cons] at h
    cases n with
    | zero => omega
    | succ n => rw [series_line_aux, ih (n+1) (by omega), ih n (by omega), line]; simp [plus, Int.add_mul]

theorem expand (x y : Vec) (f : Form) (d : Nat) (h : hom d f) :
    eval f (plus x y) = series (d+1) (coeff x y f) := by
  induction f with
  | nil => exact (series_zero (by intros; rfl)).symm
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have eu : u.length = d := h _ List.mem_cons_self
    have ef : hom d f := fun t ht => h t (List.mem_cons_of_mem _ ht)
    change _ = series (d+1) (fun k => c * line x y u k + coeff x y f k)
    rw [series_add _ (fun k => c * line x y u k) (coeff x y f), series_mul,
        series_line _ _ _ _ (by omega), ← ih ef]
    rfl

theorem line_scale (x y : Vec) (u : List Nat) (k : Nat) (a b : Int) :
    line (mult a x) (mult b y) u k =
    a ^ (u.length - k) * b ^ k * line x y u k := by
  induction u generalizing k with
  | nil =>
    cases k <;> simp [line]
  | cons i u ih =>
    cases k with
    | zero =>
      simp only [line, mult, ih, List.length_cons, Nat.sub_zero, Int.pow_succ]
      ac_rfl
    | succ k =>
      by_cases hp : k < u.length
      · rw [line, line, ih, ih, List.length_cons, Nat.succ_sub_succ,
            show u.length - k = (u.length - (k+1)) + 1 by omega,
            Int.pow_succ a, Int.pow_succ b]
        simp only [mult]; grind
      · rw [line, line, line_large _ _ u (k+1) (by omega),
            line_large _ _ u (k+1) (by omega), ih,
            List.length_cons, Nat.succ_sub_succ, Int.pow_succ b]
        simp only [mult]; grind

theorem coeff_scale (x y : Vec) {f : Form} {d : Nat} (h : hom d f) (k : Nat) (a b : Int) :
    coeff (mult a x) (mult b y) f k =
    a ^ (d-k) * b ^ k * coeff x y f k := by
  induction f with
  | nil => simp [coeff]
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have eu : u.length = d := h _ List.mem_cons_self
    have ef : hom d f := fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [coeff, coeff, line_scale, eu, ih ef]
    grind

def lowDegree (f : Form) (z : Vec) (s : Nat) := ∀ x k, s < k → coeff x z f k = 0

theorem series_dvd {q : Int} (n : Nat) (a : Nat → Int) (h : ∀ k < n, q ∣ a k) :
    q ∣ series n a := by
  induction n with
  | zero => exact ⟨0, by simp [series]⟩
  | succ n ih =>
    rw [series]
    exact Int.dvd_add (ih (by intros; apply h; omega)) (h n (by omega))

theorem scaled_dvd {f : Form} {d s : Nat} (hf : hom d f)
    (q : Int) (v z : Vec) (hl : lowDegree f z s) :
    q^(d-s) ∣ eval f (plus (mult q v) z) := by
  rw [expand _ _ _ _ hf]
  apply series_dvd
  intro k _
  by_cases hk : s < k
  · exact ⟨0, by rw [hl _ _ hk, Int.mul_zero]⟩
  have hc := coeff_scale v z hf k q 1
  have e : mult 1 z = z := by funext i; simp [mult]
  rw [e] at hc
  rw [hc]
  refine Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left ?_)
  exact ⟨q^(d-k-(d-s)), by rw [← Int.pow_add, show d-s+(d-k-(d-s)) = d-k by omega]⟩

/-- Cleared form of both divisibilities (4.2).
With a common denominator Q, let e = Q E, z = Q Z and v = T - wg. -/
theorem grid_divisibility {f : Form} {d s : Nat} (hf : hom d f)
    (Q w : Int) (v g z : Vec) (hl : lowDegree f z s) :
    Q^(d-s) ∣ eval f (plus (mult Q v) (mult (-1) z)) ∧
    (Q*w)^(d-s) ∣ eval f (plus (mult (Q*w) g) z) := by
  refine ⟨scaled_dvd hf _ _ _ ?_, scaled_dvd hf _ _ _ hl⟩
  intro x k hk
  have hc := coeff_scale x z hf k 1 (-1)
  have e : mult 1 x = x := by funext i; simp [mult]
  rw [e, hl x k hk, Int.mul_zero] at hc
  exact hc

/-- Directional all-order Euler identity. -/
theorem line_diag_zero (u : List Nat) (x y : Vec) :
    line x y u 0 = line x x u 0 := line_zero _ _ _ _

theorem line_diag_first (u : List Nat) (x : Vec) :
    line x x u 1 = (u.length : Int) * line x x u 0 := by
  induction u with
  | nil => simp [line]
  | cons i u ih =>
    simp only [line, ih, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

theorem euler_diag {f : Form} {d : Nat} (hf : hom d f) (x : Vec) :
    coeff x x f 1 = (d : Int) * eval f x := by
  induction f with
  | nil => simp [eval,coeff]
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have eu : u.length = d := hf _ List.mem_cons_self
    have ef : hom d f := fun t ht => hf t (List.mem_cons_of_mem _ ht)
    unfold eval at *
    rw [coeff, coeff, line_diag_first, eu, ih ef]
    grind

/-- Partial differentiation by one variable on squarefree input. -/
def deriv (i : Nat) : Form → Form
 | [] => []
 | (c,u)::f => if i ∈ u then (c,u.erase i) :: deriv i f else deriv i f

def sf (n : Nat) (f : Form) : Prop :=
  ∀ t ∈ f, t.2.Nodup ∧ ∀ i ∈ t.2, i < n

theorem deriv_valid {d n : Nat} {f : Form} (hf : hom d f) (hs : sf n f) (i : Nat) :
    hom (d-1) (deriv i f) ∧ sf n (deriv i f) := by
  induction f with
  | nil => simp [deriv, hom, sf]
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have eu : u.length = d := hf _ List.mem_cons_self
    obtain ⟨nu,hu⟩ := hs (c,u) List.mem_cons_self
    obtain ⟨ht,st⟩ := ih (fun t h => hf t (List.mem_cons_of_mem _ h))
      (fun t h => hs t (List.mem_cons_of_mem _ h))
    rw [deriv]
    split
    next h =>
      constructor
      · intro t h'
        rcases List.mem_cons.mp h' with rfl | hy
        · exact (List.length_erase_of_mem h).trans (congrArg (· - 1) eu)
        · exact ht _ hy
      · intro t h'
        rcases List.mem_cons.mp h' with rfl | hy
        · exact ⟨nu.erase i, fun j hj => hu j (List.erase_subset hj)⟩
        · exact st _ hy
    next => exact ⟨ht,st⟩

theorem series_single (n i : Nat) (c : Int) :
    series n (fun j => if j=i then c else 0) = if i<n then c else 0 := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, ih]; split <;> split <;> split <;> omega

def singleDeriv (x y : Vec) (u : List Nat) (k i : Nat) :=
  if i ∈ u then y i * line x y (u.erase i) k else 0

theorem sd_cons (x y : Vec) {i : Nat} {u : List Nat} (hi : i ∉ u) (k j : Nat) :
  singleDeriv x y (i::u) k j =
  (if j=i then y i * line x y u k else 0) +
  (x i * singleDeriv x y u k j +
  (if k=0 then 0 else y i * singleDeriv x y u (k-1) j)) := by
  by_cases he : j = i
  · subst j
    simp [singleDeriv, hi]
  by_cases hj : j ∈ u
  · cases k <;> simp [singleDeriv, he, Ne.symm he, hj, line] <;> grind
  · simp [singleDeriv, he, hj]

theorem sum_singleDeriv (x y : Vec) (u : List Nat) (n k : Nat)
    (hu : u.Nodup) (hi : ∀ i ∈ u, i < n) :
    series n (singleDeriv x y u k) = (↑k+1 : Int) * line x y u (k+1) := by
  induction u generalizing k with
  | nil =>
    rw [series_zero (by intros; simp [singleDeriv])]
    simp [line]
  | cons i u ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hu
    have hl : i < n := hi _ List.mem_cons_self
    have ht : ∀ j ∈ u, j < n := fun _ hj => hi _ (List.mem_cons_of_mem _ hj)
    rw [show singleDeriv x y (i::u) k = _ from funext (sd_cons x y hne k)]
    cases k with
    | zero =>
      simp only [↓reduceIte,Int.add_zero]
      rw [series_add _ (fun j => if j=i then y i * line x y u 0 else 0)
          (fun j => x i * singleDeriv x y u 0 j), series_single, if_pos hl,
          series_mul _ _ (singleDeriv x y u 0), ih 0 hn ht, line]
      grind
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      rw [series_add _ (fun j => if j=i then y i * line x y u (k+1) else 0)
          (fun j => x i * singleDeriv x y u (k+1) j + y i * singleDeriv x y u k j),
          series_single, if_pos hl, series_add _ (fun j => x i * singleDeriv x y u (k+1) j)
          (fun j => y i * singleDeriv x y u k j),
          series_mul _ _ (singleDeriv x y u (k+1)), series_mul _ _ (singleDeriv x y u k),
          ih (k+1) hn ht, ih k hn ht, line]
      grind

theorem directional {n : Nat} {f : Form} (hs : sf n f) (x y : Vec) (k : Nat) :
    series n (fun i => y i * coeff x y (deriv i f) k) =
    (↑k + 1 : Int) * coeff x y f (k+1) := by
  induction f with
  | nil =>
    rw [series_zero (by intros; simp [deriv, coeff])]
    simp [coeff]
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    obtain ⟨nu,hu⟩ := hs (c,u) List.mem_cons_self
    have ht : sf n f := fun t h => hs t (List.mem_cons_of_mem _ h)
    have e : (fun i => y i * coeff x y (deriv i ((c,u)::f)) k) =
        fun i => c * singleDeriv x y u k i + y i * coeff x y (deriv i f) k := by
      funext i
      by_cases h : i ∈ u <;> simp [deriv, coeff, h, singleDeriv] <;> grind
    rw [e, series_add _ (fun i => c * singleDeriv x y u k i)
        (fun i => y i * coeff x y (deriv i f) k), series_mul _ _ (singleDeriv x y u k),
        sum_singleDeriv x y u n k nu hu, ih ht, coeff]
    grind

/-- All iterated partials of exactly this order vanish, allowing repeated
indices because such partials are identically zero on squarefree forms. -/
def vanish (n : Nat) (x : Vec) : Nat → Form → Prop
 | 0, f => eval f x = 0
 | k+1, f => ∀ i < n, vanish n x k (deriv i f)

theorem propagate {n d h : Nat} {f : Form} {x : Vec} (hf : hom d f) (hs : sf n f)
    (le : h ≤ d) (v : vanish n x h f) : eval f x = 0 := by
  induction h generalizing d f with
  | zero => exact v
  | succ h ih =>
    have e := directional hs x x 0
    have ez : series n (fun i => x i * coeff x x (deriv i f) 0) = 0 := by
      apply series_zero
      intro i hi
      obtain ⟨hd,sd⟩ := deriv_valid hf hs i
      change x i * eval (deriv i f) x = 0
      rw [ih hd sd (by omega) (v i hi), Int.mul_zero]
    rw [ez, euler_diag hf x] at e
    have he : (d:Int) * eval f x = 0 := by simpa using e.symm
    exact (Int.mul_eq_zero.mp he).resolve_left (by omega)

theorem propagate_all {n d h : Nat} {f : Form} {x : Vec} (hf : hom d f) (hs : sf n f)
    (le : h ≤ d) (v : vanish n x h f) (k : Nat) (hk : k ≤ h) : vanish n x k f := by
  induction k generalizing d f h with
  | zero => exact propagate hf hs le v
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      intro i hi
      obtain ⟨hd,sd⟩ := deriv_valid hf hs i
      exact ih hd sd (by omega : h ≤ d-1) (v i hi) (by omega)

theorem coeff_base (x y : Vec) (f : Form) : coeff x y f 0 = eval f x := by
  unfold eval
  induction f with
  | nil => rfl
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    rw [coeff, coeff, line_zero x y x u, ih]

theorem coeff_zero {n d k : Nat} {f : Form} {x : Vec} (hf : hom d f) (hs : sf n f)
    (v : vanish n x k f) (y : Vec) : coeff x y f k = 0 := by
  induction k generalizing d f with
  | zero => rw [coeff_base]; exact v
  | succ k ih =>
    have e := directional hs x y k
    apply (Int.mul_eq_zero.mp (e.symm.trans ?_)).resolve_left (by omega)
    apply series_zero
    intro i hi
    obtain ⟨hd,sd⟩ := deriv_valid hf hs i
    rw [ih hd sd (v i hi), Int.mul_zero]

/-- Taylor expansion used by the first witness. The vector x represents Q E,
z represents Q Z, so the conclusion holds at Q(T-wg). -/
theorem first_witness {n d h s : Nat} {f : Form} {x z : Vec} (hf : hom d f) (hs : sf n f)
    (le : h ≤ d) (lo : s ≤ h) (v : vanish n x h f) (hl : lowDegree f z s) :
    eval f (plus x z) = 0 := by
  rw [expand _ _ _ _ hf]
  apply series_zero
  intro k _
  by_cases hk : h < k
  · exact hl x _ (by omega)
  exact coeff_zero hf hs (propagate_all hf hs le v k (by omega)) z

theorem eval_mult {f : Form} {d : Nat} (hf : hom d f) (x : Vec) (a : Int) :
    eval f (mult a x) = a ^ d * eval f x := by
  simpa [eval] using coeff_scale x x hf 0 a a

theorem line_congr (w : Int) (x g : Vec) (u : List Nat) :
    w ∣ line (plus x (mult w g)) (plus x (mult w g)) u 0 - line x x u 0 := by
  induction u with
  | nil => exact ⟨0, by simp [line]⟩
  | cons i u ih =>
    obtain ⟨a,h⟩ := ih
    exact ⟨x i * a + g i * line (plus x (mult w g)) (plus x (mult w g)) u 0, by
      have hh := Int.sub_eq_iff_eq_add.mp h
      rw [line, line, hh]; simp only [plus, mult]; grind⟩

theorem eval_congr (w : Int) (x g : Vec) (f : Form) :
    w ∣ eval f (plus x (mult w g)) - eval f x := by
  unfold eval
  induction f with
  | nil => exact ⟨0, by simp [coeff]⟩
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    obtain ⟨a,h⟩ := line_congr w x g u
    obtain ⟨b,j⟩ := ih
    exact ⟨c*a + b, by
      rw [coeff, coeff, Int.sub_eq_iff_eq_add.mp h, Int.sub_eq_iff_eq_add.mp j]; grind⟩

/-- Incompatibility with a normalised integer witness in collection I.
Use g equal to the negative of the modular shift. -/
theorem first_excludes {n d h s : Nat} {f : Form} {x z : Vec} (hf : hom d f) (hs : sf n f)
    (le : h ≤ d) (lo : s ≤ h) (v : vanish n x h f) (hl : lowDegree f z s)
    (Q w : Int) (hq : Q ≠ 0) (hw : 2 ≤ w) (T g : Vec)
    (hread : plus x z = mult Q (plus T (mult w g))) (hnorm : eval f T = 1) : False := by
  have e := first_witness hf hs le lo v hl
  rw [hread, eval_mult hf] at e
  have e' := (Int.mul_eq_zero.mp e).resolve_left (Int.pow_ne_zero hq)
  have h := eval_congr w T g f
  rw [e', hnorm] at h
  have q := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  omega

/-- Eighth powers allow the estimate 5B/8 without rounding.
The positive scale can be given by any integer divisor. -/
theorem lattice_zero {value delta : Int} {L D A : Nat} (hdiv : delta ∣ value)
    (hscale : 2^D ≤ delta.natAbs)
    (hbound : value.natAbs^8 * 2^L ≤ 2^A) (hlt : A < 8*D+L) : value = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  apply Nat.lt_of_lt_of_le _ hscale
  apply (Nat.pow_lt_pow_iff_left (n:=8) (by decide)).mp
  apply Nat.lt_of_mul_lt_mul_right (a:=2^L)
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm D 8]
  exact Nat.lt_of_le_of_lt hbound (Nat.pow_lt_pow_right (by decide) hlt)

theorem gap_I {m B s b L H j : Nat}
    (hL : 8 ≤ L) (hl : H ≤ 8*L) (hB : 128*B ≤ m*max H 64)
    (hs : 128*(b*s) ≤ m*H) (hj : 31*m ≤ 128*j) (hm : 0 < m) :
    8*m+5*B+8*(b*j) < 8*(b*(j-s)) + 8*(L*j) := by
  have hm8 := Nat.mul_le_mul_right m hL
  rw [Nat.mul_comm L m] at hm8
  have hmax := Nat.mul_le_mul_left m (show max H 64 ≤ 8*L by omega)
  rw [Nat.mul_left_comm m 8 L] at hmax
  have hH := Nat.mul_le_mul_left m hl
  rw [Nat.mul_left_comm m 8 L] at hH
  have hj' := Nat.mul_le_mul_left L hj
  rw [Nat.mul_left_comm L 31 m,Nat.mul_comm L m,Nat.mul_left_comm L 128 j] at hj'
  rw [Nat.mul_sub]
  omega

theorem gap_II {m d B s b q j : Nat}
    (hd : 4*d = m) (hq : 64 < q) (hB : 128*B ≤ m*q)
    (hs : 128*(b*s+q*s) ≤ m*q) (hj : m ≤ 16*j) (hm : 0 < m) :
    8*(m+d)+5*B+8*(b*j) < 8*((b+q)*(j-s)) := by
  have hm64 := Nat.mul_le_mul_right m (Nat.le_of_lt hq)
  rw [Nat.mul_comm q m] at hm64
  have hj' := Nat.mul_le_mul_left q hj
  rw [Nat.mul_comm q m,Nat.mul_left_comm q 16 j] at hj'
  rw [Nat.mul_sub,Nat.add_mul,Nat.add_mul]
  omega

theorem gap_large {m G s b H j : Nat}
    (hm : 512 ≤ m) (hg : 4*m ≤ G) (hH : G ≤ H)
    (hs : 128*(b*s+H*s) ≤ m*H) (hj : j = m/128+2) :
    8*m + 5*G + 4*j + 8*(b*j) < 8*((b+H)*(j-s)) := by
  have hj' := Nat.mul_le_mul_left H (show m+128 ≤ 128*j by omega)
  rw [Nat.mul_add, Nat.mul_comm H m,Nat.mul_comm H 128,Nat.mul_left_comm H 128 j] at hj'
  rw [Nat.mul_sub,Nat.add_mul,Nat.add_mul]
  omega

theorem retained_I {m B s b L H j : Nat} {f : Form} {v z : Vec}
    (hf : hom j f) (hlow : lowDegree f z s)
    (hL : 8 ≤ L) (hl : H ≤ 8*L) (hB : 128*B ≤ m*max H 64)
    (hs : 128*(b*s) ≤ m*H) (hj : 31*m ≤ 128*j) (hm : 0 < m)
    (hnorm : (eval f (plus (mult (2^b) v) (mult (-1) z))).natAbs^8 * 2^(8*(L*j))
         ≤ 2^(8*m+5*B+8*(b*j))) :
    eval f (plus (mult (2^b) v) (mult (-1) z)) = 0 := by
  have div := (grid_divisibility hf (2^b) 1 v v z hlow).1
  apply lattice_zero div _ hnorm (gap_I hL hl hB hs hj hm)
  rw [Int.natAbs_pow,Int.natAbs_pow,Nat.pow_mul]
  exact Nat.le_refl _

theorem modulus_scale {w : Int} {q b j s : Nat} (hw : 2^q ≤ w.natAbs) :
    2^((b+q)*(j-s)) ≤ (((2:Int)^b*w)^(j-s)).natAbs := by
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow,Nat.pow_mul,Nat.pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^b) hw) _

theorem retained_II {m d B s b q j : Nat} {f : Form} {g z : Vec} {w : Int}
    (hf : hom j f) (hlow : lowDegree f z s) (hw : 2^q ≤ w.natAbs)
    (hd : 4*d = m) (hq : 64 < q) (hB : 128*B ≤ m*q)
    (hs : 128*(b*s+q*s) ≤ m*q) (hj : m ≤ 16*j) (hm : 0 < m)
    (hnorm : (eval f (plus (mult (2^b*w) g) z)).natAbs^8
         ≤ 2^(8*(m+d)+5*B+8*(b*j))) :
    eval f (plus (mult (2^b*w) g) z) = 0 := by
  have div := (grid_divisibility hf (2^b) w g g z hlow).2
  apply lattice_zero (L:=0) div (modulus_scale hw) (by simpa using hnorm)
  exact gap_II hd hq hB hs hj hm

theorem retained_large_II {m G s b H j : Nat} {f : Form} {g z : Vec} {w : Int}
    (hf : hom j f) (hlow : lowDegree f z s) (hw : 2^H ≤ w.natAbs)
    (hm : 512 ≤ m) (hg : 4*m ≤ G) (hH : G ≤ H)
    (hs : 128*(b*s+H*s) ≤ m*H) (hj : j = m/128+2)
    (hnorm : (eval f (plus (mult (2^b*w) g) z)).natAbs^8
         ≤ 2^(8*m+5*G+4*j+8*(b*j))) :
    eval f (plus (mult (2^b*w) g) z) = 0 := by
  have div := (grid_divisibility hf (2^b) w g g z hlow).2
  apply lattice_zero (L:=0) div (modulus_scale hw) (by simpa using hnorm)
  exact gap_large hm hg hH hs hj

theorem retained_large_I {m G s b H j : Nat} {f : Form} {v z : Vec}
    (hf : hom j f) (hlow : lowDegree f z s)
    (hm : 512 ≤ m) (hg : 4*m ≤ G) (hH : G ≤ H)
    (hs : 128*(b*s+H*s) ≤ m*H) (hj : j = m/128+2)
    (hnorm : (eval f (plus (mult (2^b) v) (mult (-1) z))).natAbs^8 * 2^(8*(H*j))
         ≤ 2^(8*m+5*G+8*(b*j))) :
    eval f (plus (mult (2^b) v) (mult (-1) z)) = 0 := by
  have div := (grid_divisibility hf (2^b) 1 v v z hlow).1
  apply lattice_zero (D:=b*(j-s)) div _ hnorm
  · have e := gap_large hm hg hH hs hj
    rw [Nat.mul_sub,Nat.add_mul,Nat.add_mul] at e
    rw [Nat.mul_sub]; omega
  · rw [Int.natAbs_pow,Int.natAbs_pow,Nat.pow_mul]
    exact Nat.le_refl _

/-- Absolute sum of the first n coefficients. -/
def size : Nat → (Nat → Int) → Nat
 | 0, _ => 0
 | k+1, a => size k a + (a k).natAbs

theorem size_add (n : Nat) (a b : Nat → Int) :
    size n (fun i => a i + b i) ≤ size n a + size n b := by
  induction n with
  | zero => simp [size]
  | succ k ih =>
    simp only [size]
    have := Int.natAbs_add_le (a k) (b k)
    omega

theorem size_mul (n : Nat) (c : Int) (a : Nat → Int) :
    size n (fun i => c * a i) = c.natAbs * size n a := by
  induction n with
  | zero => simp [size]
  | succ k ih => simp only [size, ih, Nat.mul_add, Int.natAbs_mul]

theorem size_line_aux (x y : Vec) (i : Nat) (u : List Nat) (n : Nat) :
    size (n+1) (line x y (i::u)) ≤
       (x i).natAbs * size (n+1) (line x y u) + (y i).natAbs * size n (line x y u) := by
  induction n with
  | zero => simp [size,line, Int.natAbs_mul]
  | succ n ih =>
    rw [size, line]
    have h := Int.natAbs_add_le (x i * line x y u (n+1)) (y i * line x y u n)
    simp only [Int.natAbs_mul] at h
    simp only [size,Nat.mul_add] at ih ⊢
    omega

theorem size_line {x y : Vec} {R n : Nat} (u : List Nat) (k : Nat)
    (h : ∀ i < n, (x i).natAbs + (y i).natAbs ≤ R) (hu : ∀ i ∈ u, i < n) :
    size k (line x y u) ≤ R^u.length := by
  induction u generalizing k with
  | nil =>
    induction k with
    | zero => simp [size]
    | succ k ih =>
      cases k with
      | zero => simp [size,line]
      | succ k => rw [size, line]; simpa using ih
  | cons i u ih =>
    have hl : i < n := hu _ List.mem_cons_self
    have ht : ∀ j ∈ u, j < n := fun _ hj => hu _ (List.mem_cons_of_mem _ hj)
    cases k with
    | zero => simp [size]
    | succ k =>
      apply Nat.le_trans (size_line_aux x y i u k)
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (k+1) ht))
        (Nat.mul_le_mul_left _ (ih k ht)))
      rw [← Nat.add_mul, List.length_cons, Nat.pow_succ, Nat.mul_comm (R^u.length)]
      exact Nat.mul_le_mul_right _ (h i hl)

def mass : Form → Nat
 | [] => 0
 | (c,_)::f => c.natAbs + mass f

theorem size_coeff {x y : Vec} {R n d : Nat} {f : Form} (k : Nat)
    (h : ∀ i < n, (x i).natAbs + (y i).natAbs ≤ R) (hf : hom d f) (hs : sf n f) :
    size k (coeff x y f) ≤ mass f * R^d := by
  induction f with
  | nil =>
    induction k with
    | zero => simp [size]
    | succ k ih => rw [size, coeff]; simpa using ih
  | cons t f ih =>
    rcases t with ⟨c,u⟩
    have eu : u.length = d := hf _ List.mem_cons_self
    have hu := (hs (c,u) List.mem_cons_self).2
    have ht : sf n f := fun t h => hs t (List.mem_cons_of_mem _ h)
    have ef : hom d f := fun t h => hf t (List.mem_cons_of_mem _ h)
    apply Nat.le_trans (size_add k (fun i => c * line x y u i) (coeff x y f))
    rw [size_mul, mass, Nat.add_mul]
    apply Nat.add_le_add _ (ih ef ht)
    apply Nat.mul_le_mul_left
    rw [←eu]
    exact size_line u k h hu

theorem series_abs {k R : Nat} {a b : Nat → Int}
    (h : ∀ i < k, R * (a i).natAbs ≤ (b i).natAbs) :
    R * (series k a).natAbs ≤ size k b := by
  induction k with
  | zero => simp [series,size]
  | succ k ih =>
    rw [series,size]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))
    rw [Nat.mul_add]
    exact Nat.add_le_add (ih (by intro i hi; apply h; omega)) (h k (by omega))

theorem taylor_tail {n d h : Nat} {f : Form} {x y : Vec} (hf : hom d f) (hs : sf n f)
    (le : h ≤ d) (v : vanish n x h f) (R : Nat)
    (xy : ∀ i < n, (x i).natAbs + 512*(y i).natAbs ≤ R) :
    512^(h+1) * (eval f (plus x y)).natAbs ≤ mass f * R^d := by
  have hh : ∀ i < n, (x i).natAbs + (mult 512 y i).natAbs ≤ R := by
    intro i hi
    simpa [mult,Int.natAbs_mul] using xy i hi
  rw [expand x y f d hf]
  apply Nat.le_trans _ (size_coeff (d+1) hh hf hs)
  apply series_abs
  intro k _
  by_cases hk : k ≤ h
  · rw [coeff_zero hf hs (propagate_all hf hs le v _ hk) y]
    simp
  have hc := coeff_scale x y hf k 1 512
  rw [show mult 1 x = x from funext (by intro; simp [mult]), Int.one_pow, Int.one_mul] at hc
  rw [hc, Int.natAbs_mul,Int.natAbs_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : (0:Nat) < 512) (by omega))

/-- The second witness can have rational coefficients. Multiply the form by
a common denominator C. Its value at T then equals C and the sum of the
absolute coefficients is at most 2^m * |C|. -/
theorem second_excludes {m d h : Nat} {f : Form} {x y T : Vec} {C Q : Int}
    (hf : hom d f) (hs : sf m f) (hd : 4*d = m) (le : h ≤ d) (lh : 3*m < 16*(h+1))
    (v : vanish m x h f) (hq : Q ≠ 0) (hc : C ≠ 0)
    (ht : ∀ i < m, (T i).natAbs ≤ 1) (herr : ∀ i < m, 256*(y i).natAbs ≤ Q.natAbs)
    (hread : plus x y = mult Q T) (hnorm : eval f T = C)
    (hsize : mass f ≤ 2^m * C.natAbs) : False := by
  have xy : ∀ i < m, (x i).natAbs + 512*(y i).natAbs ≤ 4*Q.natAbs := by
    intro i hi
    have ex : x i + y i = Q*T i := congrFun hread i
    have ex' := Int.natAbs_add_le (Q*T i) (-y i)
    rw [Int.natAbs_neg, Int.natAbs_mul, ← ex, Int.add_neg_cancel_right] at ex'
    have h := Nat.mul_le_mul_left Q.natAbs (ht i hi)
    have hy := herr i hi
    omega
  have htay := taylor_tail hf hs le v _ xy
  rw [hread, eval_mult hf, hnorm, Int.natAbs_mul, Int.natAbs_pow] at htay
  have hi := Nat.le_trans htay (Nat.mul_le_mul_right _ hsize)
  have he : 512^(h+1) * (Q.natAbs^d * C.natAbs) ≤
      2^(m+2*d) * (Q.natAbs^d * C.natAbs) := by
    rw [Nat.pow_add 2 m,Nat.pow_mul]
    rw [Nat.mul_pow] at hi
    apply Nat.le_trans hi
    apply Nat.le_of_eq
    change 2^m * C.natAbs * ((2^2)^d * Q.natAbs^d) = _
    ac_rfl
  have hp : 0 < Q.natAbs^d*C.natAbs :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hs' := Nat.le_of_mul_le_mul_right he hp
  have bad : 2^(m+2*d) < 512^(h+1) := by
    change 2^(m+2*d) < (2^9)^(h+1)
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.not_le_of_lt bad hs'

/-- Cleared rational linear combinations after applying the evaluation
functional. No closure of the generator predicate under addition is needed. -/
inductive SpanAt (P : Form → Prop) (x : Vec) : Int → Prop where
 | zero : SpanAt P x 0
 | gen (f : Form) (hf : P f) : SpanAt P x (eval f x)
 | add {a b : Int} : SpanAt P x a → SpanAt P x b → SpanAt P x (a+b)
 | scale {a : Int} (c : Int) : SpanAt P x a → SpanAt P x (c*a)
 | clear {a : Int} (c : Int) (hc : c ≠ 0) : SpanAt P x (c*a) → SpanAt P x a

theorem span_zero {P : Form → Prop} {x : Vec} {a : Int}
    (h : ∀ f, P f → eval f x = 0) (ha : SpanAt P x a) : a = 0 := by
  induction ha with
  | zero => rfl
  | gen f hf => exact h f hf
  | add _ _ ih jh => rw [ih,jh,Int.add_zero]
  | scale _ _ ih => rw [ih,Int.mul_zero]
  | clear _ hc _ ih => exact (Int.mul_eq_zero.mp ih).resolve_left hc

/-- At each partial of the prescribed order, its value belongs to the
rational span of the retained images evaluated at the selected argument. -/
def projected (P : Form → Prop) (n : Nat) (x : Vec) : Nat → Form → Prop
 | 0, f => SpanAt P x (eval f x)
 | k+1, f => ∀ i < n, projected P n x k (deriv i f)

theorem projected_vanish {P : Form → Prop} {n k : Nat} {x : Vec} {f : Form}
    (h : ∀ u, P u → eval u x = 0) (hp : projected P n x k f) : vanish n x k f := by
  induction k generalizing f with
  | zero => exact span_zero h hp
  | succ k ih => exact fun i hi => ih (hp i hi)

def gridError (b : Nat) (w : Int) (T g z : Vec) :=
  plus (mult (2^b) (plus T (mult w (mult (-1) g)))) (mult (-1) z)

def gridApprox (b : Nat) (w : Int) (g z : Vec) := plus (mult (2^b*w) g) z

theorem collection_I {m d B s b L H h : Nat} {w : Int} {T g z : Vec}
    (hd : 4*d = m) (hh : h = m/128) (hm : 512 ≤ m)
    (hL : 8 ≤ L) (hl : H ≤ 8*L) (hw : 2 ≤ w)
    (hB : 128*B ≤ m*max H 64) (hs : 128*(b*s) ≤ m*H) (hsmall : 128*s ≤ m)
    {f : Form} (hf : hom d f) (hsf : sf m f) (hz : lowDegree f z s) (hn : eval f T = 1)
    (hp : projected (fun u => hom (d-h) u ∧ lowDegree u z s ∧
      (eval u (gridError b w T g z)).natAbs^8 * 2^(8*(L*(d-h)))
         ≤ 2^(8*m+5*B+8*(b*(d-h)))) m (gridError b w T g z) h f) : False := by
  have v : vanish m (gridError b w T g z) h f := by
    apply projected_vanish _ hp
    rintro u ⟨hu,hz',hb⟩
    exact retained_I hu hz' hL hl hB hs (by omega) (by omega) hb
  apply first_excludes hf hsf (by omega) (by omega) v hz (2^b) w
    (Int.pow_ne_zero (by decide)) hw T (mult (-1) g) _ hn
  funext i
  simp only [gridError,plus,mult]; grind

theorem collection_II {m d B s b q h : Nat} {w C : Int} {T g z : Vec}
    (hd : 4*d = m) (hh : h = 3*m/16) (hm : 512 ≤ m)
    (hq : 64 < q) (hw : 2^q ≤ w.natAbs) (hB : 128*B ≤ m*q)
    (hs : 128*(b*s+q*s) ≤ m*q)
    {f : Form} (hf : hom d f) (hsf : sf m f) (hn : eval f T = C)
    (hc : C ≠ 0) (ht : ∀ i < m, (T i).natAbs ≤ 1) (hsize : mass f ≤ 2^m*C.natAbs)
    (herr : ∀ i < m, 256*(gridError b w T g z i).natAbs ≤ (2^b : Int).natAbs)
    (hp : projected (fun u => hom (d-h) u ∧ lowDegree u z s ∧
      (eval u (gridApprox b w g z)).natAbs^8 ≤ 2^(8*(m+d)+5*B+8*(b*(d-h))))
      m (gridApprox b w g z) h f) : False := by
  have v : vanish m (gridApprox b w g z) h f := by
    apply projected_vanish _ hp
    rintro u ⟨hu,hz',hb⟩
    exact retained_II hu hz' hw hd hq hB hs (by omega) (by omega) hb
  apply second_excludes hf hsf hd (by omega) (by omega) v
    (Int.pow_ne_zero (by decide)) hc ht herr _ hn hsize
  funext i
  simp only [gridError,gridApprox,plus,mult]
  grind

theorem unrestricted_I {m d G s b H j : Nat} {w : Int} {T g z : Vec}
    (hd : 4*d = m) (hj : j = m/128+2) (hm : 512 ≤ m)
    (hg : 4*m ≤ G) (hH : G ≤ H) (hw : 2 ≤ w)
    (hs : 128*(b*s+H*s) ≤ m*H) (hsmall : 128*s ≤ m)
    {f : Form} (hf : hom d f) (hsf : sf m f) (hz : lowDegree f z s) (hn : eval f T = 1)
    (hp : projected (fun u => hom j u ∧ lowDegree u z s ∧
      (eval u (gridError b w T g z)).natAbs^8 * 2^(8*(H*j))
         ≤ 2^(8*m+5*G+8*(b*j))) m (gridError b w T g z) (d-j) f) : False := by
  have v : vanish m (gridError b w T g z) (d-j) f := by
    apply projected_vanish _ hp
    rintro u ⟨hu,hz',hb⟩
    exact retained_large_I hu hz' hm hg hH hs hj hb
  apply first_excludes hf hsf (by omega) (by omega) v hz (2^b) w
    (Int.pow_ne_zero (by decide)) hw T (mult (-1) g) _ hn
  funext i
  simp only [gridError,plus,mult]; grind

theorem unrestricted_II {m d G s b H j : Nat} {w C : Int} {T g z : Vec}
    (hd : 4*d = m) (hj : j = m/128+2) (hm : 512 ≤ m)
    (hg : 4*m ≤ G) (hH : G ≤ H) (hw : 2^H ≤ w.natAbs)
    (hs : 128*(b*s+H*s) ≤ m*H)
    {f : Form} (hf : hom d f) (hsf : sf m f) (hn : eval f T = C)
    (hc : C ≠ 0) (ht : ∀ i < m, (T i).natAbs ≤ 1) (hsize : mass f ≤ 2^m*C.natAbs)
    (herr : ∀ i < m, 256*(gridError b w T g z i).natAbs ≤ (2^b : Int).natAbs)
    (hp : projected (fun u => hom j u ∧ lowDegree u z s ∧
      (eval u (gridApprox b w g z)).natAbs^8 ≤ 2^(8*m+5*G+4*j+8*(b*j)))
      m (gridApprox b w g z) (d-j) f) : False := by
  have v : vanish m (gridApprox b w g z) (d-j) f := by
    apply projected_vanish _ hp
    rintro u ⟨hu,hz',hb⟩
    exact retained_large_II hu hz' hw hm hg hH hs hj hb
  apply second_excludes hf hsf hd (by omega) (by omega) v
    (Int.pow_ne_zero (by decide)) hc ht herr _ hn hsize
  funext i
  simp only [gridError,gridApprox,plus,mult]
  grind

/-- Rounding a coordinate of 2^b E for the list in Corollary 4.2. -/
theorem listed_coordinate {b L K : Nat} {a : Int}
    (h : K * a.natAbs ≤ 2^b) (hk : 2^b ≤ K * 2^L) (hp : 0 < K) :
    a.natAbs ≤ 2^L := Nat.le_of_mul_le_mul_left (Nat.le_trans h hk) hp

/-- The two simultaneous inequalities when neither test applies in
Corollary 4.3. The parameter u bounds the tested size m after rounding,
and t denotes the nonnegative integer precision excess. -/
theorem missed_tests {H G D L t m u : Nat} (hm : 0 < m) (hu : m ≤ 32768*u)
    (hg : G ≤ 2^m) (hfirst : H < G) (hsecond : D*(1+L)/m < t) :
    H < 2^(32768*u) ∧ D*(1+L) < 32768*u*(1+t) := by
  constructor
  · exact Nat.lt_of_lt_of_le hfirst
      (Nat.le_trans hg (Nat.pow_le_pow_right (by decide) hu))
  · have h := (Nat.div_lt_iff_lt_mul hm).mp hsecond
    rw [Nat.mul_comm t m] at h
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul hu (by omega))

end TensorLimits.Obstruction
