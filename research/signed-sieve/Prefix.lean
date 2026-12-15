import Lean

/-! Exact signed divisor kernels. Core Lean only; all sums are rational.
The result retains the negative terms discarded by a positive correlation majorant.
No analytic sieve estimate or distributional limit is assumed. -/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.SignedSieve

/-- Sum over indices 0,...,n-1. -/
def sumR (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumR f n + f n

theorem sumR_add (f g : Nat → Rat) (n : Nat) :
    sumR (fun i => f i + g i) n = sumR f n + sumR g n := by
  induction n with
  | zero => simp only [sumR]; grind
  | succ n ih => simp only [sumR, ih]; grind

theorem sumR_sub (f g : Nat → Rat) (n : Nat) :
    sumR (fun i => f i - g i) n = sumR f n - sumR g n := by
  induction n with
  | zero => simp only [sumR]; grind
  | succ n ih => simp only [sumR, ih]; grind

theorem sumR_const (c : Rat) (n : Nat) :
    sumR (fun _ => c) n = (n : Rat) * c := by
  induction n with
  | zero => simp only [sumR]; grind
  | succ n ih => simp only [sumR, ih, Rat.natCast_add]; grind

theorem sumR_scale (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumR (fun i => c * f i) n = c * sumR f n := by
  induction n with
  | zero => simp only [sumR]; grind
  | succ n ih => simp only [sumR, ih]; grind

theorem sumR_nonpos (f : Nat → Rat) (n : Nat)
    (hf : ∀ i, i < n → f i ≤ 0) : sumR f n ≤ 0 := by
  induction n with
  | zero => simp only [sumR]; grind
  | succ n ih =>
    have h := ih (fun i hi => hf i (by omega))
    have hn := hf n (by omega)
    simp only [sumR]
    grind

/-- Exact summation by parts with terminal weight w n. -/
theorem abel_identity (f w : Nat → Rat) (n : Nat) :
    sumR (fun i => w i * f i) n =
      w n * sumR f n +
        sumR (fun i => (w i - w (i+1)) * sumR f (i+1)) n := by
  induction n with
  | zero => simp only [sumR]; grind
  | succ n ih =>
    simp only [sumR] at ih ⊢
    grind

/-- Only prefixes and adjacent weights inside this finite row are required. -/
theorem weighted_prefix_nonpos (f w : Nat → Rat) (n : Nat)
    (hf : ∀ k, k ≤ n → sumR f k ≤ 0)
    (hw : 0 ≤ w n)
    (hdec : ∀ i, i < n → w (i+1) ≤ w i) :
    sumR (fun i => w i * f i) n ≤ 0 := by
  rw [abel_identity]
  have hlast := Rat.mul_le_mul_of_nonneg_left (hf n (by omega)) hw
  have hsum : sumR (fun i => (w i - w (i+1)) * sumR f (i+1)) n ≤ 0 := by
    apply sumR_nonpos
    intro i hi
    have hd := hdec i hi
    have hm := Rat.mul_le_mul_of_nonneg_left (hf (i+1) (by omega))
      (show 0 ≤ w i - w (i+1) by grind)
    grind
  grind

/-- Count positive multiples, including empty rows and modulus one. -/
theorem positive_multiples (q H : Nat) :
    sumR (fun i => if q ∣ i+1 then (1 : Rat) else 0) H = (H/q : Nat) := by
  induction H with
  | zero => simp [sumR]
  | succ H ih =>
    simp only [sumR, ih, Nat.succ_div]
    split <;> simp_all [Rat.natCast_add] <;> grind

structure Term where
  modulus : Nat
  coefficient : Rat

def kernel : List Term → Nat → Rat
  | [], _ => 0
  | t::ts, h => (if t.modulus ∣ h then t.coefficient else 0) + kernel ts h

def mass : List Term → Rat
  | [] => 0
  | t::ts => t.coefficient / (t.modulus : Rat) + mass ts

def defect : List Term → Nat → Rat
  | [], _ => 0
  | t::ts, H => t.coefficient * ((H % t.modulus : Nat) : Rat) /
      (t.modulus : Rat) + defect ts H

def Valid (ts : List Term) : Prop :=
  ∀ t ∈ ts, 0 < t.modulus ∧ 0 ≤ t.coefficient

private theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Lean.Grind.Field.IsOrdered.inv_nonneg_iff.mpr hb)

private theorem floor_remainder (H q : Nat) (hq : 0 < q) :
    ((H/q : Nat) : Rat) = (H : Rat)/(q : Rat) - ((H%q : Nat) : Rat)/(q : Rat) := by
  have hq0 : (q : Rat) ≠ 0 := by
    intro h
    have hh := Rat.natCast_eq_zero_iff.mp h
    omega
  have hcast := congrArg (fun n : Nat => (n : Rat)) (Nat.mod_add_div H q)
  simp only [Rat.natCast_add, Rat.natCast_mul] at hcast
  have hc1 := Rat.div_mul_cancel (a := (H : Rat)) hq0
  have hc2 := Rat.div_mul_cancel (a := ((H%q : Nat) : Rat)) hq0
  grind

/-- Exact discrepancy is a nonnegative sum of fractional remainders. -/
theorem kernel_prefix_exact (ts : List Term) (hvalid : Valid ts) (H : Nat) :
    sumR (fun i => kernel ts (i+1)) H = (H : Rat) * mass ts - defect ts H := by
  induction ts with
  | nil => simp [kernel, mass, defect, sumR_const] <;> grind
  | cons t ts ih =>
    have ht := hvalid t (by simp)
    have hts : Valid ts := fun u hu => hvalid u (by simp [hu])
    simp only [kernel]
    rw [sumR_add]
    have hid : (fun i => if t.modulus ∣ i+1 then t.coefficient else 0) =
        (fun i => t.coefficient * (if t.modulus ∣ i+1 then (1 : Rat) else 0)) := by
      funext i
      split <;> simp_all
    rw [hid, sumR_scale, positive_multiples, floor_remainder H t.modulus ht.1, ih hts]
    simp only [mass, defect]
    grind

theorem defect_nonneg (ts : List Term) (hvalid : Valid ts) (H : Nat) :
    0 ≤ defect ts H := by
  induction ts with
  | nil => simp [defect]
  | cons t ts ih =>
    have ht := hvalid t (by simp)
    have hts : Valid ts := fun u hu => hvalid u (by simp [hu])
    have htail := ih hts
    have hnum := Rat.mul_nonneg ht.2 (Rat.natCast_nonneg (a := H % t.modulus))
    have hdiv := div_nonneg hnum (Rat.natCast_nonneg (a := t.modulus))
    simp only [defect]
    grind

theorem normalized_prefix_exact (ts : List Term) (hvalid : Valid ts)
    (hnorm : mass ts = 1) (H : Nat) :
    sumR (fun i => kernel ts (i+1) - 1) H = -defect ts H := by
  rw [sumR_sub, kernel_prefix_exact ts hvalid H, sumR_const, hnorm]
  grind

/-- Signed row bound; individual covariances may be positive. -/
theorem normalized_weighted_row_nonpos (ts : List Term) (hvalid : Valid ts)
    (hnorm : mass ts = 1) (w : Nat → Rat) (H : Nat)
    (hw : 0 ≤ w H) (hdec : ∀ i, i < H → w (i+1) ≤ w i) :
    sumR (fun i => w i * (kernel ts (i+1) - 1)) H ≤ 0 := by
  apply weighted_prefix_nonpos _ w H
  · intro k _
    rw [normalized_prefix_exact ts hvalid hnorm k]
    have h := defect_nonneg ts hvalid k
    grind
  · exact hw
  · exact hdec

#print axioms positive_multiples
#print axioms abel_identity
#print axioms kernel_prefix_exact
#print axioms defect_nonneg
#print axioms normalized_prefix_exact
#print axioms normalized_weighted_row_nonpos

end Erdos460.SignedSieve

