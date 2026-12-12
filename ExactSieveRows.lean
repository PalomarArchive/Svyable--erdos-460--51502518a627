module
public import WeightedDivisorBudget

/-!
# Exact normalized divisor rows

The finite positive-mixture argument written in
`research/FullVarianceLogShells.md`, section 1, is made explicit here.
For a positive divisor spectrum with normalized mass `sum c(s)/s = 1`,
averaging along a complete decreasing row leaves no positive covariance.
The spectrum may change with the row, as required for nested sieve cutoffs.

This file proves a finite combinatorial theorem, not a pointwise estimate
for the anchored greedy sum. Connecting it to a random sieve requires an
exact CRT pair-probability identity and the displayed normalization for
every actual row; those are explicit hypotheses, not installed axioms.
-/

@[expose] public section
open scoped BigOperators

namespace Erdos460.ExactSieveRows
open Erdos460.SieveMoments Erdos460.WeightedDivisorBudget

/-- A positive divisor expansion, evaluated at a strictly positive gap. -/
noncomputable def divisorKernel (S : Finset ℕ) (c : ℕ → ℝ) (gap : ℕ) : ℝ :=
  ∑ s ∈ S.filter (fun s => s ∣ gap), c s

/-- Exact one-row interchange: a divisor contributes precisely at the
positive multiples of that divisor, with the original row weights. -/
theorem divisor_expansion_row (w : ℕ → ℝ) (i h : ℕ)
    (S : Finset ℕ) (c : ℕ → ℝ) (hs : ∀ s ∈ S, 0 < s) :
    (∑ t ∈ Finset.range h,
      (w i * w (i+t+1)) * divisorKernel S c (t+1)) =
      ∑ s ∈ S, c s *
        ∑ j ∈ Finset.range (h/s), w i * w (i+(j+1)*s) := by
  classical
  calc
    _ = ∑ t ∈ Finset.range h, ∑ s ∈ S,
        if s ∣ t+1 then c s * (w i * w (i+t+1)) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      unfold divisorKernel
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hd : s ∣ t+1 <;> simp [hd, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hsm
      rw [multiple_row_eq_filter w i h s (hs s hsm),
        Finset.mul_sum, Finset.sum_filter]

/-- Weighted row estimate for a finite divisor spectrum. The normalization
budget is exact; no exponential majorant or discarded local factor occurs. -/
theorem divisor_row_budget (w : ℕ → ℝ) (i h : ℕ)
    (S : Finset ℕ) (c : ℕ → ℝ)
    (hw : Antitone w) (hn : ∀ j, 0 ≤ w j)
    (hs : ∀ s ∈ S, 0 < s) (hc : ∀ s ∈ S, 0 ≤ c s) :
    (∑ t ∈ Finset.range h,
      (w i * w (i+t+1)) * divisorKernel S c (t+1)) ≤
      (∑ s ∈ S, c s / (s : ℝ)) *
        ∑ t ∈ Finset.range h, w i * w (i+t+1) := by
  rw [divisor_expansion_row w i h S c hs, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro s hsm
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs s hsm
  have hm := decreasing_pair_row_bound w hw hn i s h (hs s hsm)
  have hd : (∑ j ∈ Finset.range (h/s), w i * w (i+(j+1)*s)) ≤
      (∑ t ∈ Finset.range h, w i * w (i+t+1)) / (s : ℝ) :=
    (le_div_iff₀ hsR).2 (by simpa only [mul_comm] using hm)
  calc
    _ ≤ c s * ((∑ t ∈ Finset.range h, w i * w (i+t+1)) / (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hd (hc s hsm)
    _ = _ := by ring

/-- A normalized divisor mixture has nonpositive covariance along every
complete decreasing row. Individual pair covariances may be positive. -/
theorem normalized_row_nonpos (w : ℕ → ℝ) (i h : ℕ)
    (S : Finset ℕ) (c : ℕ → ℝ)
    (hw : Antitone w) (hn : ∀ j, 0 ≤ w j)
    (hs : ∀ s ∈ S, 0 < s) (hc : ∀ s ∈ S, 0 ≤ c s)
    (hunit : ∑ s ∈ S, c s / (s : ℝ) = 1) :
    (∑ t ∈ Finset.range h,
      (w i * w (i+t+1)) * (divisorKernel S c (t+1)-1)) ≤ 0 := by
  have hb := divisor_row_budget w i h S c hw hn hs hc
  rw [hunit, one_mul] at hb
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  exact sub_nonpos.mpr hb

/-- The normalized spectrum may depend on the first offset. This is the
finite mechanism needed for increasing, unequal sieve cutoffs. -/
theorem changing_spectrum_offDiagonal_nonpos (w : ℕ → ℝ) (h : ℕ)
    (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hw : Antitone w) (hn : ∀ j, 0 ≤ w j)
    (hs : ∀ i < h, ∀ s ∈ S i, 0 < s)
    (hc : ∀ i < h, ∀ s ∈ S i, 0 ≤ c i s)
    (hunit : ∀ i < h, ∑ s ∈ S i, c i s / (s : ℝ) = 1) :
    (∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
      (w i * w (i+t+1)) * (divisorKernel (S i) (c i) (t+1)-1)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  have hir := Finset.mem_range.mp hi
  exact normalized_row_nonpos w i (h-1-i) (S i) (c i) hw hn
    (hs i hir) (hc i hir) (hunit i hir)

/-- The second moment is bounded by its diagonal once an exact
covariance expansion has been supplied. This is a certificate interface:
the expansion is a named hypothesis, not a theorem about actual integers. -/
theorem variance_le_diagonal_of_expansion
    (w : ℕ → ℝ) (h : ℕ) (S : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ)
    (hw : Antitone w) (hn : ∀ j, 0 ≤ w j)
    (hs : ∀ i < h, ∀ s ∈ S i, 0 < s)
    (hc : ∀ i < h, ∀ s ∈ S i, 0 ≤ c i s)
    (hunit : ∀ i < h, ∑ s ∈ S i, c i s / (s : ℝ) = 1)
    (variance diagonal : ℝ)
    (hexpansion : variance = diagonal + 2 *
      ∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
        (w i * w (i+t+1)) *
          (divisorKernel (S i) (c i) (t+1)-1)) :
    variance ≤ diagonal := by
  have hoff := changing_spectrum_offDiagonal_nonpos w h S c hw hn hs hc hunit
  linarith

/-- The exact local sieve factor has unit average over gap residues,
including modulus two. Its zero base factor must not be divided out. -/
theorem local_factor_unit_mass (q : ℝ) (hq : 2 ≤ q) :
    (1 - 1 / (q-1)^2) + (q / (q-1)^2) / q = 1 := by
  have hq0 : q ≠ 0 := by linarith
  have hqm : q-1 ≠ 0 := by linarith
  field_simp [hq0, hqm]
  <;> ring

theorem local_factor_nonneg (q : ℝ) (hq : 2 ≤ q) :
    0 ≤ 1 - 1 / (q-1)^2 ∧ 0 ≤ q / (q-1)^2 := by
  have hmul : 0 ≤ q * (q-2) := mul_nonneg (by linarith) (by linarith)
  have hs : 1 ≤ (q-1)^2 := by nlinarith
  have hpos : 0 < (q-1)^2 := by linarith
  constructor
  · have hi : 1 / (q-1)^2 ≤ 1 := by
      apply (div_le_iff₀ hpos).2
      nlinarith
    linarith
  · exact div_nonneg (by linarith) (sq_nonneg _)

end Erdos460.ExactSieveRows

#print axioms Erdos460.ExactSieveRows.divisor_expansion_row
#print axioms Erdos460.ExactSieveRows.divisor_row_budget
#print axioms Erdos460.ExactSieveRows.normalized_row_nonpos
#print axioms Erdos460.ExactSieveRows.changing_spectrum_offDiagonal_nonpos
#print axioms Erdos460.ExactSieveRows.variance_le_diagonal_of_expansion
#print axioms Erdos460.ExactSieveRows.local_factor_unit_mass
#print axioms Erdos460.ExactSieveRows.local_factor_nonneg
