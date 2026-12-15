/- Core-only cross-multiplied exponential tilts and rank-window
   payment. Analytic prime sums are not formalized in this file. -/
namespace RoughRankWindow460

theorem pow_base_mono {a b : Nat} (h : a ≤ b) (k : Nat) :
    a^k ≤ b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right a ih)
      (Nat.mul_le_mul_left (b^k) h)

/-- For z=a/b <= 1 and r <= k, z^k <= z^r after clearing
    denominators (and without needing a nonzero denominator here). -/
theorem low_tilt_cross {a b r k : Nat} (hab : a ≤ b) (hr : r ≤ k) :
    a^k * b^r ≤ a^r * b^k := by
  let d := k-r
  have hk : k=r+d := by dsimp [d]; omega
  calc
    a^k * b^r = (a^r * b^r) * a^d := by
      rw [hk, Nat.pow_add]
      ac_rfl
    _ ≤ (a^r * b^r) * b^d :=
      Nat.mul_le_mul_left _ (pow_base_mono hab d)
    _ = a^r * b^k := by
      rw [hk, Nat.pow_add]
      ac_rfl

/-- For z=a/b >= 1 and k <= r, z^k <= z^r. -/
theorem high_tilt_cross {a b r k : Nat} (hba : b ≤ a) (hk : k ≤ r) :
    a^k * b^r ≤ a^r * b^k := by
  have h := low_tilt_cross (a:=b) (b:=a) (r:=k) (k:=r) hba hk
  simpa only [Nat.mul_comm] using h

theorem rank_trichotomy (l r u : Nat) :
    r ≤ l ∨ (l < r ∧ r ≤ u) ∨ u < r := by omega

/-- With all contributions measured at the SAME endpoint, if low
    rank plus proper uses at most half the required total mass,
    the middle and upper rank pieces must pay the remaining half. -/
theorem middle_rank_payment (g p l m h : Nat)
    (hg : g ≤ p+l+m+h) (hl : 2*(p+l) ≤ g) :
    g ≤ 2*(m+h) := by omega

theorem prime_square_control :
    7*7 = 49 ∧ (1:Nat)^2 * 2 ≤ 1 * 2^2 ∧
    (5:Nat)^2 * 4^3 ≤ 5^3 * 4^2 := by decide

#print axioms pow_base_mono
#print axioms low_tilt_cross
#print axioms high_tilt_cross
#print axioms rank_trichotomy
#print axioms middle_rank_payment
#print axioms prime_square_control
end RoughRankWindow460
