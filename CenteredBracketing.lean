module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Sharp finite quadratic bracketing of centered fluctuations

For an arbitrary finite probability law, a variable between two others has
variance at most the sum of their variances plus half the squared gap of their
means. No independence is needed. The coefficient one half is sharp.

This is a finite kernel for the moving-cutoff sieve sandwich in
`research/CenteredRoughPrefixLimit.md`. It does not formalize the infinite
rough-prefix law or prove pointwise Erdős #460.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.CenteredBracketing

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Weighted mean. Positivity and total mass one are explicit hypotheses. -/
noncomputable def mean (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

/-- Variance under a finite normalized law. -/
noncomputable def variance (w f : ι → ℝ) : ℝ := mean w (fun i => (f i - mean w f) ^ 2)

theorem mean_add (w f g : ι → ℝ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_const (w : ι → ℝ) (hm : ∑ i, w i = 1) (c : ℝ) :
    mean w (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, hm, one_mul]

theorem mean_mono (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hfg : ∀ i, f i ≤ g i) : mean w f ≤ mean w g := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hw i)

/-- Expand a second moment around an arbitrary deterministic center. -/
theorem mean_sq_sub (w f : ι → ℝ) (hm : ∑ i, w i = 1) (c : ℝ) :
    mean w (fun i => (f i - c) ^ 2) =
      mean w (fun i => f i ^ 2) - 2 * c * mean w f + c ^ 2 := by
  calc
    mean w (fun i => (f i - c) ^ 2) =
        ∑ i, (w i * f i ^ 2 - (2 * c) * (w i * f i) + c ^ 2 * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = mean w (fun i => f i ^ 2) - 2 * c * mean w f + c ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hm, mul_one, mean]

theorem variance_eq (w f : ι → ℝ) (hm : ∑ i, w i = 1) :
    variance w f = mean w (fun i => f i ^ 2) - mean w f ^ 2 := by
  rw [variance, mean_sq_sub w f hm]
  ring

theorem variance_nonneg (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ variance w f := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- The mean minimizes the mean squared distance to a deterministic center. -/
theorem mean_sq_sub_eq_variance (w f : ι → ℝ) (hm : ∑ i, w i = 1) (c : ℝ) :
    mean w (fun i => (f i - c) ^ 2) = variance w f + (mean w f - c) ^ 2 := by
  rw [mean_sq_sub w f hm c, variance_eq w f hm]
  ring

theorem variance_le_mean_sq_sub (w f : ι → ℝ) (hm : ∑ i, w i = 1) (c : ℝ) :
    variance w f ≤ mean w (fun i => (f i - c) ^ 2) := by
  rw [mean_sq_sub_eq_variance w f hm c]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- An interior point's squared distance from a center is at most the sum of
the two endpoint squared distances. -/
theorem square_le_endpoint_squares (l t u c : ℝ) (hlt : l ≤ t) (htu : t ≤ u) :
    (t - c) ^ 2 ≤ (l - c) ^ 2 + (u - c) ^ 2 := by
  by_cases h : t ≤ c
  · have hp : 0 ≤ (t - l) * (2 * c - t - l) :=
      mul_nonneg (sub_nonneg.mpr hlt) (by linarith)
    nlinarith [sq_nonneg (u - c)]
  · have hp : 0 ≤ (u - t) * (u + t - 2 * c) :=
      mul_nonneg (sub_nonneg.mpr htu) (by linarith)
    nlinarith [sq_nonneg (l - c)]

/-- Quadratic bracketing retaining the target's position between the two
endpoint means. All three variables may be fully dependent. -/
theorem variance_le_endpoint_mean_product (w lower target upper : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hl : ∀ i, lower i ≤ target i) (hu : ∀ i, target i ≤ upper i) :
    variance w target ≤ variance w lower + variance w upper +
      2 * (mean w target - mean w lower) * (mean w upper - mean w target) := by
  let c := mean w lower + mean w upper - mean w target
  have hb : mean w (fun i => (target i - c) ^ 2) ≤
      mean w (fun i => (lower i - c) ^ 2) +
        mean w (fun i => (upper i - c) ^ 2) := by
    calc
      _ ≤ mean w (fun i => (lower i - c) ^ 2 + (upper i - c) ^ 2) :=
        mean_mono w _ _ hw (fun i =>
          square_le_endpoint_squares (lower i) (target i) (upper i) c (hl i) (hu i))
      _ = _ := mean_add w _ _
  rw [mean_sq_sub_eq_variance w target hm c,
    mean_sq_sub_eq_variance w lower hm c,
    mean_sq_sub_eq_variance w upper hm c] at hb
  dsimp only [c] at hb
  nlinarith

/-- Endpoint-only form. The coefficient one half is sharp. -/
theorem variance_le_endpoint_variances (w lower target upper : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hl : ∀ i, lower i ≤ target i) (hu : ∀ i, target i ≤ upper i) :
    variance w target ≤ variance w lower + variance w upper +
      (mean w upper - mean w lower) ^ 2 / 2 := by
  have h := variance_le_endpoint_mean_product w lower target upper hw hm hl hu
  nlinarith [sq_nonneg (2 * mean w target - mean w lower - mean w upper)]

/-- Replace endpoint variances and the mean gap by usable numerical bounds. -/
theorem variance_le_endpoint_bounds (w lower target upper : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hl : ∀ i, lower i ≤ target i) (hu : ∀ i, target i ≤ upper i)
    (a b gap : ℝ) (hlo : variance w lower ≤ a) (hup : variance w upper ≤ b)
    (hgap : mean w upper - mean w lower ≤ gap) :
    variance w target ≤ a + b + gap ^ 2 / 2 := by
  have hmean : mean w lower ≤ mean w upper :=
    mean_mono w lower upper hw (fun i => (hl i).trans (hu i))
  have hpos : 0 ≤ mean w upper - mean w lower := sub_nonneg.mpr hmean
  have hp : 0 ≤ (gap - (mean w upper - mean w lower)) *
      (gap + (mean w upper - mean w lower)) :=
    mul_nonneg (sub_nonneg.mpr hgap) (by linarith)
  have hmain := variance_le_endpoint_variances w lower target upper hw hm hl hu
  nlinarith

/-- Common endpoint envelope for a dyadic sieve block. -/
theorem variance_le_common_endpoint_bound (w lower target upper : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hl : ∀ i, lower i ≤ target i) (hu : ∀ i, target i ≤ upper i)
    (v gap : ℝ) (hlo : variance w lower ≤ v) (hup : variance w upper ≤ v)
    (hgap : mean w upper - mean w lower ≤ gap) :
    variance w target ≤ 2 * v + gap ^ 2 / 2 := by
  have h := variance_le_endpoint_bounds w lower target upper hw hm hl hu v v gap hlo hup hgap
  linarith

noncomputable def twoPointWeight : Bool → ℝ := fun _ => 1 / 2
noncomputable def twoPointLower : Bool → ℝ := fun b => if b then 0 else -1
noncomputable def twoPointTarget : Bool → ℝ := fun b => if b then 1 else -1
noncomputable def twoPointUpper : Bool → ℝ := fun b => if b then 1 else 0

theorem two_point_probability :
    (∀ i, 0 ≤ twoPointWeight i) ∧ (∑ i, twoPointWeight i) = 1 := by
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  constructor
  · intro i
    norm_num [twoPointWeight]
  · norm_num [twoPointWeight, hb]

theorem two_point_bracket :
    (∀ i, twoPointLower i ≤ twoPointTarget i) ∧
      (∀ i, twoPointTarget i ≤ twoPointUpper i) := by
  constructor <;> intro i <;> cases i <;>
    norm_num [twoPointLower, twoPointTarget, twoPointUpper]

theorem two_point_moments :
    mean twoPointWeight twoPointLower = -(1 / 2) ∧
    mean twoPointWeight twoPointTarget = 0 ∧
    mean twoPointWeight twoPointUpper = 1 / 2 ∧
    variance twoPointWeight twoPointLower = 1 / 4 ∧
    variance twoPointWeight twoPointTarget = 1 ∧
    variance twoPointWeight twoPointUpper = 1 / 4 := by
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  norm_num [variance, mean, hb, twoPointWeight, twoPointLower, twoPointTarget, twoPointUpper]

/-- Equality fixture for the endpoint-only inequality. -/
theorem two_point_sharp :
    variance twoPointWeight twoPointTarget =
      variance twoPointWeight twoPointLower + variance twoPointWeight twoPointUpper +
        (mean twoPointWeight twoPointUpper - mean twoPointWeight twoPointLower) ^ 2 / 2 := by
  rcases two_point_moments with ⟨hl, ht, hu, hvl, hvt, hvu⟩
  rw [hvl, hvt, hvu, hl, hu]
  norm_num

/-- The same valid probability fixture rejects every smaller coefficient. -/
theorem coefficient_half_necessary (c : ℝ)
    (h : variance twoPointWeight twoPointTarget ≤
      variance twoPointWeight twoPointLower + variance twoPointWeight twoPointUpper +
        c * (mean twoPointWeight twoPointUpper - mean twoPointWeight twoPointLower) ^ 2) :
    1 / 2 ≤ c := by
  rcases two_point_moments with ⟨hl, ht, hu, hvl, hvt, hvu⟩
  rw [hvl, hvt, hvu, hl, hu] at h
  norm_num at h
  linarith

#print axioms mean_sq_sub
#print axioms variance_nonneg
#print axioms mean_sq_sub_eq_variance
#print axioms square_le_endpoint_squares
#print axioms variance_le_endpoint_mean_product
#print axioms variance_le_endpoint_variances
#print axioms variance_le_endpoint_bounds
#print axioms variance_le_common_endpoint_bound
#print axioms two_point_probability
#print axioms two_point_bracket
#print axioms two_point_moments
#print axioms two_point_sharp
#print axioms coefficient_half_necessary

end Erdos460.CenteredBracketing
