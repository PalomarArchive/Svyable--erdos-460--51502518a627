/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under MIT license as described in the repository LICENSE.

The nonnegative divisor expansion is the finite arithmetic mechanism in
Eric Li, arXiv:2606.17955v1, Lemma 4.6, and in the earlier research notes
in this repository. This file formalizes its exact defect and one-sided
prefix inequality, including p = 2. No analytic sieve theorem is used.
-/
module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace Erdos460.CenteredRough

noncomputable def primeCorrelation (Q : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ Q, if p ∣ h then (p : ℝ) / ((p : ℝ) - 1)
    else 1 - 1 / ((p : ℝ) - 1) ^ 2

noncomputable def correlationBase (p : ℕ) : ℝ :=
  1 - 1 / ((p : ℝ) - 1) ^ 2

noncomputable def correlationDelta (p : ℕ) : ℝ :=
  (p : ℝ) / ((p : ℝ) - 1) ^ 2

noncomputable def correlationCoefficient (Q T : Finset ℕ) : ℝ :=
  (∏ p ∈ T, correlationDelta p) * ∏ p ∈ Q \ T, correlationBase p

def correlationModulus (T : Finset ℕ) : ℕ := ∏ p ∈ T, p

theorem correlationBase_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ correlationBase p := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) - 2)]
  have hsqpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by linarith
  have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ (1 : ℝ) :=
    (div_le_one hsqpos).2 hsq
  unfold correlationBase
  linarith

theorem correlationDelta_nonneg (p : ℕ) : 0 ≤ correlationDelta p := by
  unfold correlationDelta
  positivity

theorem correlationBase_add_delta {p : ℕ} (hp : p.Prime) :
    correlationBase p + correlationDelta p = (p : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold correlationBase correlationDelta
  field_simp [hp1]
  <;> ring

theorem correlation_local_mass {p : ℕ} (hp : p.Prime) :
    correlationDelta p / (p : ℝ) + correlationBase p = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold correlationDelta correlationBase
  field_simp [hp0, hp1]
  <;> ring

theorem correlation_prime_prod_dvd_iff (T : Finset ℕ) (n : ℕ)
    (hp : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hnot ih =>
    have hp' : p.Prime := hp p (Finset.mem_insert_self _ _)
    have hT : ∀ q ∈ T, q.Prime := fun q hq =>
      hp q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp' (hT q hq)).mpr
        (by
          intro he
          subst q
          exact hnot hq)
    rw [Finset.prod_insert hnot]
    constructor
    · intro h q hq
      rcases Finset.mem_insert.mp hq with he | hq'
      · subst q
        exact dvd_trans (dvd_mul_right p _) h
      · exact (ih hT).mp (dvd_trans (dvd_mul_left _ p) h) q hq'
    · intro h
      exact hc.mul_dvd_of_dvd_of_dvd
        (h p (Finset.mem_insert_self _ _))
        ((ih hT).mpr (fun q hq => h q (Finset.mem_insert_of_mem hq)))

theorem correlation_delta_product (T : Finset ℕ) (h : ℕ)
    (hp : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, if p ∣ h then correlationDelta p else 0) =
      if correlationModulus T ∣ h then ∏ p ∈ T, correlationDelta p else 0 := by
  classical
  by_cases hd : ∀ p ∈ T, p ∣ h
  · have hd' : correlationModulus T ∣ h :=
      (correlation_prime_prod_dvd_iff T h hp).2 hd
    rw [if_pos hd']
    exact Finset.prod_congr rfl (fun p hpT => if_pos (hd p hpT))
  · have hd' : ¬correlationModulus T ∣ h :=
      fun hdiv => hd ((correlation_prime_prod_dvd_iff T h hp).1 hdiv)
    rw [if_neg hd']
    push Not at hd
    obtain ⟨p, hpT, hpd⟩ := hd
    exact Finset.prod_eq_zero hpT (by simp [hpd])

theorem primeCorrelation_expansion (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (h : ℕ) :
    primeCorrelation Q h =
      ∑ T ∈ Q.powerset, if correlationModulus T ∣ h
        then correlationCoefficient Q T else 0 := by
  classical
  calc
    primeCorrelation Q h =
        ∏ p ∈ Q, ((if p ∣ h then correlationDelta p else 0) + correlationBase p) := by
      apply Finset.prod_congr rfl
      intro p hpQ
      by_cases hpd : p ∣ h
      · simp only [if_pos hpd]
        simpa only [add_comm] using (correlationBase_add_delta (hp p hpQ)).symm
      · simp [hpd, correlationBase]
    _ = _ := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T hT
      have hTp : ∀ p ∈ T, p.Prime := fun p hpT =>
        hp p (Finset.mem_powerset.mp hT hpT)
      rw [correlation_delta_product T h hTp]
      by_cases hd : correlationModulus T ∣ h <;>
        simp [hd, correlationCoefficient]

theorem correlationCoefficient_nonneg (Q T : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) : 0 ≤ correlationCoefficient Q T := by
  unfold correlationCoefficient
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p _ => correlationDelta_nonneg p)
  · exact Finset.prod_nonneg
      (fun p hpm => correlationBase_nonneg (hp p (Finset.mem_sdiff.mp hpm).1))

theorem correlationModulus_pos (Q T : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (hT : T ∈ Q.powerset) :
    0 < correlationModulus T := by
  apply Finset.prod_pos
  intro p hpT
  exact (hp p (Finset.mem_powerset.mp hT hpT)).pos

theorem correlationCoefficient_div (Q T : Finset ℕ) :
    correlationCoefficient Q T / (correlationModulus T : ℝ) =
      (∏ p ∈ T, correlationDelta p / (p : ℝ)) * ∏ p ∈ Q \ T, correlationBase p := by
  unfold correlationCoefficient correlationModulus
  rw [Nat.cast_prod, Finset.prod_div_distrib]
  ring

theorem correlationCoefficient_mass (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) :
    (∑ T ∈ Q.powerset,
      correlationCoefficient Q T / (correlationModulus T : ℝ)) = 1 := by
  calc
    _ = ∑ T ∈ Q.powerset,
        (∏ p ∈ T, correlationDelta p / (p : ℝ)) * ∏ p ∈ Q \ T, correlationBase p := by
      apply Finset.sum_congr rfl
      intro T _
      exact correlationCoefficient_div Q T
    _ = ∏ p ∈ Q, (correlationDelta p / (p : ℝ) + correlationBase p) :=
      (Finset.prod_add _ _ Q).symm
    _ = ∏ _p ∈ Q, (1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro p hpQ
      exact correlation_local_mass (hp p hpQ)
    _ = 1 := by simp

theorem correlation_sum_divisibility (m H : ℕ) (c : ℝ) :
    (∑ h ∈ Finset.Icc 1 H, if m ∣ h then c else 0) = ((H / m : ℕ) : ℝ) * c := by
  classical
  have hI : Finset.Icc 1 H = Finset.Ioc 0 H := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI, ← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]

theorem primeCorrelation_prefix_sum_eq (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (H : ℕ) :
    (∑ h ∈ Finset.Icc 1 H, primeCorrelation Q h) =
      ∑ T ∈ Q.powerset,
        ((H / correlationModulus T : ℕ) : ℝ) * correlationCoefficient Q T := by
  simp_rw [primeCorrelation_expansion Q hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  exact correlation_sum_divisibility (correlationModulus T) H
    (correlationCoefficient Q T)

theorem primeCorrelation_prefix_le (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (H : ℕ) :
    (∑ h ∈ Finset.Icc 1 H, primeCorrelation Q h) ≤ (H : ℝ) := by
  classical
  calc
    _ = ∑ T ∈ Q.powerset,
        ((H / correlationModulus T : ℕ) : ℝ) * correlationCoefficient Q T := by
      exact primeCorrelation_prefix_sum_eq Q hp H
    _ ≤ ∑ T ∈ Q.powerset,
        ((H : ℝ) / (correlationModulus T : ℝ)) * correlationCoefficient Q T := by
      apply Finset.sum_le_sum
      intro T hT
      have hm : (0 : ℝ) < (correlationModulus T : ℝ) := by
        exact_mod_cast correlationModulus_pos Q T hp hT
      apply mul_le_mul_of_nonneg_right _ (correlationCoefficient_nonneg Q T hp)
      apply (le_div_iff₀ hm).2
      exact_mod_cast Nat.div_mul_le_self H (correlationModulus T)
    _ = (H : ℝ) *
        (∑ T ∈ Q.powerset, correlationCoefficient Q T / (correlationModulus T : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ = (H : ℝ) := by rw [correlationCoefficient_mass Q hp, mul_one]

theorem primeCorrelation_prefix_defect (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (H : ℕ) :
    (H : ℝ) - (∑ h ∈ Finset.Icc 1 H, primeCorrelation Q h) =
      ∑ T ∈ Q.powerset, correlationCoefficient Q T *
        (((H % correlationModulus T : ℕ) : ℝ) / (correlationModulus T : ℝ)) := by
  rw [primeCorrelation_prefix_sum_eq Q hp]
  calc
    _ = ∑ T ∈ Q.powerset,
        ((H : ℝ) * (correlationCoefficient Q T / (correlationModulus T : ℝ)) -
          ((H / correlationModulus T : ℕ) : ℝ) * correlationCoefficient Q T) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        correlationCoefficient_mass Q hp, mul_one]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro T hT
      have hm : (correlationModulus T : ℝ) ≠ 0 := by
        have hpos := correlationModulus_pos Q T hp hT
        exact_mod_cast ne_of_gt hpos
      have hdiv : ((H % correlationModulus T : ℕ) : ℝ) +
          (correlationModulus T : ℝ) * ((H / correlationModulus T : ℕ) : ℝ) =
          (H : ℝ) := by
        exact_mod_cast Nat.mod_add_div H (correlationModulus T)
      rw [← hdiv]
      field_simp [hm]
      <;> ring

theorem primeCorrelation_prefix_eq_of_primes_dvd (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (H : ℕ) (hH : ∀ p ∈ Q, p ∣ H) :
    (∑ h ∈ Finset.Icc 1 H, primeCorrelation Q h) = (H : ℝ) := by
  have hzero : (∑ T ∈ Q.powerset, correlationCoefficient Q T *
      (((H % correlationModulus T : ℕ) : ℝ) / (correlationModulus T : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro T hT
    have hpT : ∀ p ∈ T, p.Prime :=
      fun p hpT => hp p (Finset.mem_powerset.mp hT hpT)
    have hd : correlationModulus T ∣ H :=
      (correlation_prime_prod_dvd_iff T H hpT).2
        (fun p hpT => hH p (Finset.mem_powerset.mp hT hpT))
    simp [Nat.mod_eq_zero_of_dvd hd]
  have hdef := primeCorrelation_prefix_defect Q hp H
  rw [hzero] at hdef
  linarith

theorem primeCorrelation_nonneg (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (h : ℕ) : 0 ≤ primeCorrelation Q h := by
  rw [primeCorrelation_expansion Q hp]
  apply Finset.sum_nonneg
  intro T _
  split_ifs
  · exact correlationCoefficient_nonneg Q T hp
  · exact le_rfl

theorem primeCorrelation_prefix_range_le (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (H : ℕ) :
    (∑ h ∈ Finset.range H, primeCorrelation Q (h + 1)) ≤ (H : ℝ) := by
  have he : (∑ h ∈ Finset.range H, primeCorrelation Q (h + 1)) =
      ∑ h ∈ Finset.Icc 1 H, primeCorrelation Q h := by
    refine Finset.sum_bij (fun h _ => h + 1) ?_ ?_ ?_ ?_
    · intro h hh
      have hr := Finset.mem_range.mp hh
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h hh k hk heq
      omega
    · intro h hh
      have hr := Finset.mem_Icc.mp hh
      exact ⟨h - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro h hh
      rfl
  rw [he]
  exact primeCorrelation_prefix_le Q hp H

end Erdos460.CenteredRough
