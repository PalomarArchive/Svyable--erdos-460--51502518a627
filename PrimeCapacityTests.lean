import PrimeCapacity

open Erdos460 Erdos460.PrimeCapacity
open scoped BigOperators

example : PureWitness 20 3 9 := by
  have h := prime_power_is_witness (p := 3) (k := 2) (n := 20)
    (by decide) (by decide) (by decide)
  norm_num at h
  exact h

example : PureWitness 8 2 4 := by
  have h := prime_power_is_witness (p := 2) (k := 2) (n := 8)
    (by decide) (by decide) (by decide)
  norm_num at h
  exact h

example : PureWitness 3 2 2 := prime_is_witness (by decide) (by decide)

-- Sharp falsifier: both 2 and 3 can occupy translate 6 below 7.
-- A packing bound ignoring the separation hypothesis double-counts it.
example : (2 : ℕ) ∣ 6 ∧ (3 : ℕ) ∣ 6 ∧ 6 < 7 := by decide
example : (∑ _p ∈ ({2,3} : Finset ℕ), (1:ℝ)/((7-6:ℕ):ℝ))
    > weight 7 ({6} : Finset ℕ) := by
  norm_num [weight,Finset.sum_insert]

-- The capacity budget is valid even for the empty family.
example {b : Bool} {n : ℕ} {A : Finset ℕ} (hG : Greedy b n A) :
    0 ≤ weight n A := by
  simpa using full_witness_budget hG ∅ id (by simp) (by simp)
    (by simp) (by simp)


-- Strict improvement: 2*3 < 11, yet their pure-power deadlines 8,9
-- exceed the last shared multiple 6. At 13, the common owner 12 is legal.
example : (2*3 : ℕ) < 11 ∧ ((11-1)/(2*3))*(2*3) < max 8 9 := by decide
example : (2 : ℕ) ∣ 12 ∧ (3 : ℕ) ∣ 12 ∧ 8 ≤ (12 : ℕ) ∧
    9 ≤ (12 : ℕ) ∧ 12 < (13 : ℕ) := by decide
example {m : ℕ} (hm : m < 11) (h2 : 2 ∣ m) (h3 : 3 ∣ m) : m ≤ 6 := by
  have h := shared_owner_ceiling (p := 2) (q := 3) (n := 11)
    (by decide) (by decide) (by decide) hm h2 h3
  norm_num at h
  exact h
