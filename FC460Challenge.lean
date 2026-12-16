/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Modified by Sven Hardy Benson, 2026: definitions copied from
FormalConjectures/ErdosProblems/460.lean (commit a84bc00d47c5d147f24ff94f59c32c1509ceb188)
into the namespace FCReference.Erdos460; the FormalConjecturesUtil import and the
problem statements were removed, and three Comparator statement slots were added.
-/
module
public import Mathlib
@[expose] public section
namespace FCReference.Erdos460

/-- Selected values through candidate t, including zero when `includeZero` is true. -/
def greedyPrefix (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
      let s := greedyPrefix includeZero n t
      if t + 1 = 1 ∨ ∀ b ∈ s, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) s else s

/-- Exactly the positive selected values strictly below n. -/
def selected (includeZero : Bool) (n : ℕ) : Finset ℕ :=
  (greedyPrefix includeZero n (n - 1)).filter (fun a => 0 < a ∧ a < n)

/-- The original subsum condition, including primes equal to a. -/
def Proper (n a : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ∣ n - a

/-- No prime at most a divides n-a; this handles n-a=1 correctly. -/
def Rough (n a : ℕ) : Prop := ¬ Proper n a

noncomputable def totalSum (includeZero : Bool) (n : ℕ) : ℝ :=
  ∑ a ∈ selected includeZero n, (1 : ℝ) / (a : ℝ)

noncomputable def properSum (includeZero : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected includeZero n).filter (Proper n), (1 : ℝ) / (a : ℝ)

noncomputable def roughSum (includeZero : Bool) (n : ℕ) : ℝ := by
  classical
  exact ∑ a ∈ (selected includeZero n).filter (Rough n), (1 : ℝ) / (a : ℝ)

/-! Comparator contract only. The solution never imports this file. -/

theorem properSum_dyadic (b : Bool) (m : ℕ) (hm : 0 < m) :
    ∃ n ∈ Finset.Ioc m (2*m), properSum b n ≤ 84 := by
  sorry

theorem properSum_frequently_le (b : Bool) (B : ℝ) (hB : 42 < B) (K : ℕ) :
    ∃ n > K, properSum b n ≤ B := by
  sorry

theorem erdos_460_parts_ii_neg :
    ¬ Filter.Tendsto (properSum true) Filter.atTop Filter.atTop := by
  sorry

end FCReference.Erdos460
