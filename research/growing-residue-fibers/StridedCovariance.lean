import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.StridedCovariance

/-- A stride `q` shortens the recurrence modulus by its common divisor. -/
def effective (d q : Nat) : Nat := d / Nat.gcd d q

theorem effective_pos (d q : Nat) (hd : 0 < d) : 0 < effective d q :=
  Nat.div_gcd_pos_of_pos_left q hd

/-- This is valid for composite moduli as well as primes. -/
theorem stride_dvd_iff (d q h : Nat) (hd : 0 < d) :
    d ∣ q * h ↔ effective d q ∣ h := by
  have hg : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd
  have he : Nat.gcd d q * effective d q = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul]
  constructor
  · intro hx
    apply Nat.dvd_of_mul_dvd_mul_left hg
    simpa only [he] using hx
  · intro hx
    have hmul := Nat.mul_dvd_mul_left (Nat.gcd d q) hx
    simpa only [he] using hmul

/-- The literal number of positive positions through `H` hit by the stride. -/
def hitCount (d q : Nat) : Nat → Nat
  | 0 => 0
  | H + 1 => hitCount d q H + if d ∣ q * (H + 1) then 1 else 0

/-- Exact, including the endpoint; no independence hypothesis. -/
theorem hitCount_eq_div (d q H : Nat) (hd : 0 < d) :
    hitCount d q H = H / effective d q := by
  induction H with
  | zero => simp [hitCount]
  | succ H ih =>
    simp only [hitCount, ih, stride_dvd_iff d q (H + 1) hd, Nat.succ_div]

/-- Exact unnormalized discrepancy. -/
theorem count_defect (d q H : Nat) (hd : 0 < d) :
    effective d q * hitCount d q H + H % effective d q = H := by
  rw [hitCount_eq_div d q H hd]
  exact Nat.div_add_mod H (effective d q)

def sumUp (f : Nat → Int) : Nat → Int
  | 0 => 0
  | H + 1 => sumUp f H + f (H + 1)

def total (xs : List Int) : Int := xs.foldr (· + ·) 0

structure Term where
  modulus : Nat
  coefficient : Int

/-- A denominator-cleared, correctly centered divisor indicator. -/
def residual (t : Term) (q h : Nat) : Int :=
  t.coefficient * ((effective t.modulus q : Int) *
    (if t.modulus ∣ q * h then 1 else 0) - 1)

def row (ts : List Term) (q h : Nat) : Int :=
  total (ts.map fun t => residual t q h)

/-- The prefix discrepancy is exactly the negative Euclidean remainder. -/
theorem residual_prefix (t : Term) (q H : Nat) (hd : 0 < t.modulus) :
    sumUp (residual t q) H =
      -t.coefficient * (H % effective t.modulus q : Nat) := by
  have hn : ∀ J, sumUp (residual t q) J =
      t.coefficient * ((effective t.modulus q : Int) * hitCount t.modulus q J - J) := by
    intro J
    induction J with
    | zero => simp [sumUp, hitCount]
    | succ J ih =>
      rw [sumUp, ih]
      simp only [residual, hitCount]
      split <;> simp_all only [Int.natCast_add, Int.natCast_one, Int.natCast_zero, Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_zero] <;> omega
  rw [hn]
  have hc := count_defect t.modulus q H hd
  have hi : (effective t.modulus q : Int) * hitCount t.modulus q H +
      (H % effective t.modulus q : Nat) = H := by
    exact_mod_cast hc
  have he : (effective t.modulus q : Int) * hitCount t.modulus q H - H =
      -(H % effective t.modulus q : Nat) := by omega
  rw [he, Int.mul_neg, Int.neg_mul]

/-- An exact defect formula for every nonnegative divisor-polynomial expansion. -/
theorem row_prefix (ts : List Term) (q H : Nat)
    (hd : ∀ t ∈ ts, 0 < t.modulus) :
    sumUp (row ts q) H =
      -total (ts.map fun t => t.coefficient * (H % effective t.modulus q : Nat)) := by
  have hsadd (f g : Nat → Int) (J : Nat) :
      sumUp (fun h => f h + g h) J = sumUp f J + sumUp g J := by
    induction J with
    | zero => rfl
    | succ J ih => simp only [sumUp, ih]; omega
  induction ts with
  | nil =>
    have hzero (J : Nat) : sumUp (fun _ => 0) J = 0 := by
      induction J with
      | zero => rfl
      | succ J ih => simp [sumUp, ih]
    exact hzero H
  | cons t ts ih =>
    have hp := residual_prefix t q H (hd t (by simp))
    have ht := ih (fun u hu => hd u (by simp [hu]))
    have hrow : row (t :: ts) q = fun h => residual t q h + row ts q h := rfl
    rw [hrow, hsadd, hp, ht]
    simp only [List.map_cons, total, List.foldr_cons, Int.neg_mul, Int.neg_add]

theorem row_prefix_nonpos (ts : List Term) (q H : Nat)
    (hd : ∀ t ∈ ts, 0 < t.modulus)
    (hc : ∀ t ∈ ts, 0 ≤ t.coefficient) :
    sumUp (row ts q) H ≤ 0 := by
  rw [row_prefix ts q H hd]
  have hn : 0 ≤ total (ts.map fun t =>
      t.coefficient * (H % effective t.modulus q : Nat)) := by
    induction ts with
    | nil => simp [total]
    | cons t ts ih =>
      have h0 := hc t (by simp)
      have hrest := ih (fun u hu => hd u (by simp [hu]))
        (fun u hu => hc u (by simp [hu]))
      have hm : 0 ≤ t.coefficient * (H % effective t.modulus q : Nat) :=
        Int.mul_nonneg h0 (Int.natCast_nonneg _)
      simp only [List.map_cons, total, List.foldr_cons] at hrest ⊢
      omega
  omega

/-- Finite Abel summation in exact scaled integer arithmetic. -/
theorem weighted_prefix_nonpos (x w : Nat → Int) (H : Nat)
    (hx : ∀ J ≤ H, sumUp x J ≤ 0)
    (hw : ∀ J ≤ H, 0 ≤ w J)
    (hm : ∀ J < H, w (J + 1) ≤ w J) :
    sumUp (fun h => w h * x h) H ≤ 0 := by
  have aux : ∀ J ≤ H, sumUp (fun h => w h * x h) J ≤ w J * sumUp x J := by
    intro J
    induction J with
    | zero => simp [sumUp]
    | succ J ih =>
      intro hJ
      have hle := ih (by omega)
      have hsign := hx J (by omega)
      have hmono := hm J (by omega)
      have hmul : w J * sumUp x J ≤ w (J + 1) * sumUp x J :=
        Int.mul_le_mul_of_nonpos_right hmono hsign
      simp only [sumUp]
      have hex : w (J + 1) * sumUp x J + w (J + 1) * x (J + 1) =
          w (J + 1) * (sumUp x J + x (J + 1)) := by rw [Int.mul_add]
      omega
  exact Int.le_trans (aux H (by omega))
    (Int.mul_nonpos_of_nonneg_of_nonpos (hw H (by omega)) (hx H (by omega)))

/-- Apply the arithmetic prefix sign to any decreasing nonnegative rational weight,
after clearing its finitely many denominators. -/
theorem weighted_row_nonpos (ts : List Term) (q H : Nat) (w : Nat → Int)
    (hd : ∀ t ∈ ts, 0 < t.modulus)
    (hc : ∀ t ∈ ts, 0 ≤ t.coefficient)
    (hw : ∀ J ≤ H, 0 ≤ w J)
    (hm : ∀ J < H, w (J + 1) ≤ w J) :
    sumUp (fun h => w h * row ts q h) H ≤ 0 :=
  weighted_prefix_nonpos (row ts q) w H
    (fun J _ => row_prefix_nonpos ts q J hd hc) hw hm

/-- When all divisor moduli are unpinned, there is no stride correction. -/
theorem effective_eq_of_coprime (d q : Nat) (h : Nat.gcd d q = 1) :
    effective d q = d := by simp [effective, h]

/-- Omitting the gcd correction fails even in the smallest nontrivial case. -/
theorem incorrect_centering_falsifier :
    (2 * (if (2 : Nat) ∣ 2 * 1 then 1 else 0) - 1 : Int) = 1 ∧
    residual ⟨2, 1⟩ 2 1 = 0 := by decide

theorem nonzero_defect_control :
    sumUp (row [⟨3, 2⟩, ⟨5, 1⟩] 2) 7 = -4 := by decide

#print axioms effective_pos
#print axioms stride_dvd_iff
#print axioms hitCount_eq_div
#print axioms count_defect
#print axioms residual_prefix
#print axioms row_prefix
#print axioms row_prefix_nonpos
#print axioms weighted_prefix_nonpos
#print axioms weighted_row_nonpos
#print axioms effective_eq_of_coprime
#print axioms incorrect_centering_falsifier
#print axioms nonzero_defect_control

end Erdos460.StridedCovariance
