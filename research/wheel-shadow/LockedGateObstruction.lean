import SquareTailCompletion

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.Acquisition.SquareTail

/-- The signed-wheel period for the original fixed-root family factors
entirely into three elementary pieces. -/
theorem locked_period_factor (M : Nat) :
    lockedEndpoint M - base M = base M * ((3*M)*(3*M+2)) := by
  have hpoly (t : Nat) : (t+1)*(t+1) = 1+t*(t+2) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  have hfactor (B t : Nat) :
      2*((B*(t+1))*(B*(t+1))) =
        2*(B*B) + (2*(B*B))*(t*(t+2)) := by
    calc
      _ = (2*(B*B))*((t+1)*(t+1)) := by ac_rfl
      _ = (2*(B*B))*(1+t*(t+2)) := by rw [hpoly]
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  have he : lockedEndpoint M = base M + base M * ((3*M)*(3*M+2)) :=
    hfactor (threeFreeProduct M) (3*M)
  omega

/-- A prime is coprime to every strictly smaller positive integer. -/
theorem prime_coprime_smaller {p a : Nat} (hp : Prime p)
    (ha : 0 < a) (hap : a < p) : Nat.Coprime p a := by
  change Nat.gcd p a = 1
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h | h
  · exact h
  · have hd : p ∣ a := h ▸ Nat.gcd_dvd_right p a
    have hl := Nat.le_of_dvd ha hd
    omega

/-- A period factored into positive pieces no larger than s cannot
supply a prime p strictly above s. -/
theorem prime_above_period_factors {s u v p : Nat} (hp : Prime p)
    (hsp : s < p) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v)
    (hus : u ≤ s) (hvs : v ≤ s) : ¬ p ∣ s*(u*v) := by
  intro hd
  have hsu := (prime_coprime_smaller hp hs hsp).dvd_of_dvd_mul_left hd
  have hvd := (prime_coprime_smaller hp hu (by omega)).dvd_of_dvd_mul_left hsu
  have hle := Nat.le_of_dvd hv hvd
  omega

/-- The three-free product contains M or M-1 as a divisor. -/
theorem threeFreeProduct_near (M : Nat) : M ≤ threeFreeProduct M + 1 := by
  have hB := (threeFreeProduct_spec M).1
  by_cases hmod : M%3 = 0
  · by_cases hz : M=0
    · omega
    · have hrem : (M-1)%3 ≠ 0 := by omega
      have hd := (threeFreeProduct_spec M).2.2 (M-1) (by omega) hrem
      have hl := Nat.le_of_dvd hB hd
      omega
  · have hd := (threeFreeProduct_spec M).2.2 M (Nat.le_refl M) hmod
    have hl := Nat.le_of_dvd hB hd
    omega

/-- Outside the single M=3 exception, all three period factors are at
most the natural shift. -/
theorem locked_period_factor_bound {M : Nat} (hM : 2 ≤ M) (hne : M ≠ 3) :
    3*M+2 ≤ base M := by
  by_cases htwo : M=2
  · subst M
    decide
  · let B := threeFreeProduct M
    have hnear : M ≤ B+1 := threeFreeProduct_near M
    have hfour : 4 ≤ M := by omega
    have hB3 : 3 ≤ B := by omega
    have hmul := Nat.mul_le_mul_left B hB3
    rw [Nat.mul_comm B 3] at hmul
    change 3*M+2 ≤ 2*(B*B)
    omega

/-- For the original lockedEndpoint, the positive-shift wheel theorem
has no eligible prime at its natural shift once M>=2. This rules out
that certificate, not selection of any particular offset. -/
theorem locked_natural_gate_absent {M p : Nat} (hM : 2 ≤ M)
    (hp : Prime p) (hsp : base M < p) :
    ¬ (∀ q, Prime q → q ≤ base M+p → q ∣ lockedEndpoint M-base M) := by
  intro hw
  by_cases hthree : M=3
  · subst M
    have h5 : Prime 5 := by
      refine ⟨by decide, ?_⟩
      intro d hd
      have hle := Nat.le_of_dvd (by decide : 0 < 5) hd
      have hf : ∀ d : Fin 6, d.val ∣ 5 → d.val=1 ∨ d.val=5 := by decide
      exact hf ⟨d, by omega⟩ hd
    have hb : base 3=8 := by decide
    have hd := hw 5 h5 (by omega)
    exact (by decide : ¬ 5 ∣ lockedEndpoint 3-base 3) hd
  · have hb := locked_period_factor_bound hM hthree
    have hd := hw p hp (by omega)
    rw [locked_period_factor] at hd
    exact prime_above_period_factors hp hsp (base_pos M)
      (by omega) (by omega) (by omega) hb hd

-- M=1 is a genuine boundary exception: the natural shift is 2,
-- all primes through 5 divide its period30, and offset5 is selected.
example : base 1=2 ∧ lockedEndpoint 1=32 ∧ lockedEndpoint 1-base 1=30 := by decide
example : 2 ∣ 30 ∧ 3 ∣ 30 ∧ 5 ∣ 30 := by decide
example : scan (lockedEndpoint 1) 6 = [0,1,3,5] := by decide

-- Absence of this certificate is not absence of tail selections.
example : (scan (lockedEndpoint 2) 20).contains 19 = true := by decide
example : (scan (lockedEndpoint 3) 20).contains 19 = true := by decide

#print axioms locked_period_factor
#print axioms prime_coprime_smaller
#print axioms prime_above_period_factors
#print axioms threeFreeProduct_near
#print axioms locked_period_factor_bound
#print axioms locked_natural_gate_absent

end Erdos460.Acquisition.SquareTail
