/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import ElementaryCharge
public import ElementaryTail
public import OffsetTransport

@[expose] public section
open scoped BigOperators
open Filter
namespace Erdos460.ElementaryMean
open Erdos460 ElementaryCharge ElementaryDyadic ElementaryTail

/-- Uniform elementary mean for arbitrary admissible families. No
greedy or rough-set containment assumption and no analytic input. -/
theorem proper_mean_42 (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) :
    (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ 42*(N:ℝ) := by
  have hc := proper_prefix_le_charging_budgets N A hA cutoff
    (fun p hp ↦ cutoff_pos hp.pos)
  have hf := far_prime_budget N
  have hn := near_translate_budget N
  have hfar := mul_le_mul_of_nonneg_left hf (show 0 ≤ (N:ℝ) by positivity)
  linarith only [hc,hfar,hn]

/-- Every nonempty dyadic interval contains a proper sum at most 85,
even for arbitrary admissible families. -/
theorem proper_dyadic_85 (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (m : ℕ) (hm : 0 < m) :
    ∃ n ∈ Finset.Ioc m (2*m), properWeight n (A n) ≤ 85 := by
  classical
  by_contra hnone
  push_neg at hnone
  have hs : Finset.Ioc m (2*m) ⊆ Finset.Icc 1 (2*m) := by
    intro n hn
    have hi := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,hi.2⟩
  have hblock : (∑ n ∈ Finset.Ioc m (2*m), properWeight n (A n)) ≤
      ∑ n ∈ Finset.Icc 1 (2*m), properWeight n (A n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ ↦ by
      unfold properWeight weight
      exact Finset.sum_nonneg (fun _ _ ↦ by positivity))
  have hlo : (m:ℝ)*85 ≤ ∑ n ∈ Finset.Ioc m (2*m), properWeight n (A n) := by
    calc
      _ = ∑ _n ∈ Finset.Ioc m (2*m), (85:ℝ) := by
        simp [show 2*m-m=m by omega,nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun n hn ↦ le_of_lt (hnone n hn))
  have hmean := proper_mean_42 (2*m) A hA
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  push_cast at hmean
  linarith

/-- Original canonical offset rule: explicit late bounded subsequences. -/
theorem canonical_proper_bounded_85 (b : Bool) (K : ℕ) :
    ∃ n ≥ K, truncatedWeight n (properOffsets n (canonicalOffsets b n)) ≤ 85 := by
  let A : ℕ → Finset ℕ := fun n ↦ offsetPrefix n (canonicalOffsets b n)
  have hA : ∀ n, Admissible n (A n) :=
    fun n ↦ (offsetPrefix_greedy (canonicalOffsets_rule b n)).1
  obtain ⟨n,hn,hle⟩ := proper_dyadic_85 A hA (K+1) (by omega)
  have hi := Finset.mem_Ioc.mp hn
  refine ⟨n,by omega,?_⟩
  rw [truncatedProperWeight_eq_properWeight]
  exact hle

/-- Explicit unconditional oscillation in both initial conventions. -/
theorem canonical_proper_oscillation_85 (b : Bool) (H : ℝ) (K : ℕ) :
    (∃ n ≥ K, truncatedWeight n (properOffsets n (canonicalOffsets b n)) ≤ 85) ∧
    (∃ n ≥ K, H < truncatedWeight n (properOffsets n (canonicalOffsets b n))) :=
  ⟨canonical_proper_bounded_85 b K, canonical_truncatedProper_unbounded b H K⟩

theorem canonical_proper_not_tendsto_elementary (b : Bool) :
    ¬ Tendsto (fun n ↦ truncatedWeight n (properOffsets n (canonicalOffsets b n)))
      atTop atTop := by
  intro h
  obtain ⟨K,hK⟩ := eventually_atTop.1 (tendsto_atTop.1 h (86:ℝ))
  obtain ⟨n,hn,hle⟩ := canonical_proper_bounded_85 b K
  have hh := hK n hn
  linarith

end Erdos460.ElementaryMean

#print axioms Erdos460.ElementaryMean.proper_mean_42
#print axioms Erdos460.ElementaryMean.proper_dyadic_85
#print axioms Erdos460.ElementaryMean.canonical_proper_bounded_85
#print axioms Erdos460.ElementaryMean.canonical_proper_oscillation_85
#print axioms Erdos460.ElementaryMean.canonical_proper_not_tendsto_elementary
