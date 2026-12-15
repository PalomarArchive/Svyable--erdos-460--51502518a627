import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

set_option warningAsError true
open scoped BigOperators
open Filter
namespace Erdos460Localization

noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, 1 / ((n-a : ℕ) : ℝ)

noncomputable def shortWeight (n Y : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A.filter fun a => n-a < Y)

noncomputable def tailWeight (n Y : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A.filter fun a => Y ≤ n-a)

def cut (r n : ℕ) : ℕ := 2 ^ (Nat.log 2 n / r)

noncomputable def primePrefix (n : ℕ) : ℝ :=
  ∑ p ∈ n.primesBelow, 1 / (p : ℝ)

noncomputable def primeBand (n Y : ℕ) : ℝ :=
  ∑ p ∈ n.primesBelow with Y ≤ p, 1 / (p : ℝ)

theorem weight_split (n Y : ℕ) (A : Finset ℕ) :
    shortWeight n Y A + tailWeight n Y A = weight n A := by
  classical
  unfold shortWeight tailWeight weight
  rw [← Finset.sum_union]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : n-a < Y <;> simp [h, Nat.le_of_not_lt]
  · rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega

theorem short_le_weight (n Y : ℕ) (A : Finset ℕ) :
    shortWeight n Y A ≤ weight n A := by
  unfold shortWeight weight
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (by intros; positivity)

theorem primeBand_eq_sub {n Y : ℕ} (hY : Y ≤ n) :
    primeBand n Y = primePrefix n - primePrefix Y := by
  classical
  have heq : n.primesBelow.filter (fun p => p < Y) = Y.primesBelow := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_,hp⟩,hpy⟩
      exact ⟨hpy,hp⟩
    · rintro ⟨hpy,hp⟩
      exact ⟨⟨hpy.trans_le hY,hp⟩,hpy⟩
  have hsplit : primePrefix Y + primeBand n Y = primePrefix n := by
    unfold primePrefix primeBand
    rw [← heq, ← Finset.sum_union]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : p < Y <;> simp [h, Nat.le_of_not_lt]
    · rw [Finset.disjoint_left]
      intro p hp hq
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      omega
  linarith

theorem cutoff_properties {r n : ℕ} (hr : 1 ≤ r) (hn : 2^r ≤ n) :
    2 ≤ cut r n ∧ cut r n ≤ n ∧
      Real.log (n : ℝ) ≤ (2*(r : ℝ))*Real.log (cut r n : ℝ) ∧
      (Nat.log 2 n + 1 : ℝ) ≤ (2*(r : ℝ))*(Nat.log 2 n / r : ℕ) := by
  let J := Nat.log 2 n
  let k := J/r
  have hn0 : n ≠ 0 := by have hh : 0 < (2:ℕ)^r := Nat.pow_pos (by decide); omega
  have hJ : r ≤ J := by
    change r ≤ Nat.log 2 n
    rw [← Nat.log_pow (by decide : 1 < 2) r]
    exact Nat.log_mono_right hn
  have hk : 1 ≤ k := by
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa using hJ)
  have hkJ : k ≤ J := Nat.div_le_self J r
  have hJupper : J+1 ≤ 2*r*k := by
    have hm := Nat.mod_lt J (by omega : 0 < r)
    have he := Nat.mod_add_div J r
    have h1 : J+1 ≤ r*k+r := by change J+1 ≤ r*(J/r)+r; omega
    calc
      J+1 ≤ r*k+r := h1
      _ = r*(k+1) := by ring
      _ ≤ r*(2*k) := Nat.mul_le_mul_left r (by omega)
      _ = 2*r*k := by ring
  have hcut2 : 2 ≤ cut r n := by
    change 2 ≤ 2^k
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hcutn : cut r n ≤ n := by
    change 2^k ≤ n
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hkJ).trans (Nat.pow_log_le_self 2 hn0)
  have hnlog : Real.log (n : ℝ) ≤ ((J+1 : ℕ) : ℝ)*Real.log 2 := by
    have hnp : (n : ℝ) ≤ ((2^(J+1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    have hh := Real.log_le_log (by positivity : 0 < (n : ℝ)) hnp
    simpa [Real.log_pow] using hh
  have hcutlog : Real.log (cut r n : ℝ) = (k : ℝ)*Real.log 2 := by
    change Real.log (((2^k : ℕ) : ℝ)) = _
    simp [Real.log_pow]
  have hcast : ((J+1 : ℕ) : ℝ) ≤ (2*(r : ℝ))*(k : ℝ) := by exact_mod_cast hJupper
  refine ⟨hcut2,hcutn,?_,?_⟩
  · rw [hcutlog]
    calc
      _ ≤ ((J+1 : ℕ) : ℝ)*Real.log 2 := hnlog
      _ ≤ ((2*(r : ℝ))*(k : ℝ))*Real.log 2 :=
        mul_le_mul_of_nonneg_right hcast (Real.log_nonneg (by norm_num))
      _ = _ := by ring
  · simpa [J,k] using hcast

/-- An explicit prime harmonic band bound from the weak Mertens estimate. -/
theorem primeBand_bounded {C : ℝ}
    (hM : ∀ N : ℕ, 2 ≤ N →
      |primePrefix N - Real.log (Real.log (N : ℝ))| ≤ C)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 2^r ≤ n) :
    primeBand n (cut r n) ≤ 2*C + Real.log (2*(r : ℝ)) := by
  obtain ⟨hY,hYn,hlog,_⟩ := cutoff_properties hr hn
  rw [primeBand_eq_sub hYn]
  have h1 := (abs_le.mp (hM n (hY.trans hYn))).2
  have h2 := (abs_le.mp (hM (cut r n) hY)).1
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hYpos : 0 < Real.log (cut r n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < cut r n by omega))
  have hrpos : 0 < 2*(r : ℝ) := by positivity
  have hh := Real.log_le_log hpos hlog
  rw [Real.log_mul hrpos.ne' hYpos.ne'] at hh
  linarith

/-- This is the exact logical direction needed for localization:
bounded tails are sufficient for equivalence of pointwise divergence,
and the same exceptional subsequence witnesses failure in both directions. -/
theorem tendsto_iff_short_of_tail_bound (r : ℕ) (A : ℕ → Finset ℕ)
    (C : ℝ) (N : ℕ) (h : ∀ n ≥ N, tailWeight n (cut r n) (A n) ≤ C) :
    Tendsto (fun n => weight n (A n)) atTop atTop ↔
      Tendsto (fun n => shortWeight n (cut r n) (A n)) atTop atTop := by
  rw [tendsto_atTop_atTop, tendsto_atTop_atTop]
  constructor
  · intro hfull b
    obtain ⟨K,hK⟩ := hfull (b+C)
    refine ⟨max N K, fun n hn => ?_⟩
    have hf := hK n ((le_max_right N K).trans hn)
    have ht := h n ((le_max_left N K).trans hn)
    have hs := weight_split n (cut r n) (A n)
    linarith
  · intro hshort b
    obtain ⟨K,hK⟩ := hshort b
    exact ⟨K,fun n hn => (hK n hn).trans (short_le_weight n (cut r n) (A n))⟩

/-- Switching from the inclusive Mertens prefix to the strict prefix
costs at most one, including at a prime endpoint. -/
theorem strict_prefix_mertens {C : ℝ}
    (hM : ∀ N : ℕ, 2 ≤ N →
      |primePrefix (N+1) - Real.log (Real.log (N : ℝ))| ≤ C) :
    ∀ N : ℕ, 2 ≤ N →
      |primePrefix N - Real.log (Real.log (N : ℝ))| ≤ C+1 := by
  intro N hN
  have h := abs_le.mp (hM N hN)
  have hstep : primePrefix (N+1) =
      primePrefix N + if N.Prime then 1 / (N : ℝ) else 0 := by
    unfold primePrefix
    rw [Nat.primesBelow, Nat.primesBelow, Finset.range_add_one, Finset.filter_insert]
    by_cases hp : N.Prime
    · simp [hp, Finset.sum_insert, add_comm]
    · simp [hp]
  have ht : 0 ≤ (if N.Prime then 1 / (N : ℝ) else 0) ∧
      (if N.Prime then 1 / (N : ℝ) else 0) ≤ 1 := by
    split
    · constructor
      · positivity
      · exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
    · simp
  rw [hstep] at h
  apply abs_le.mpr
  constructor <;> linarith [ht.1,ht.2,h.1,h.2]

/-- Exact full-tail localization from the two existing analytic certificates:
Mertens prime harmonic control and dyadic rough residual control.
The assignment inequality is the paper's prime-charge decomposition.
All three interfaces are explicit and independent of the selected family. -/
theorem uniform_tail_of_certificates
    (C E : ℝ) (hC : 0 ≤ C)
    (hM : ∀ N : ℕ, 2 ≤ N →
      |primePrefix N - Real.log (Real.log (N : ℝ))| ≤ E)
    (A : ℕ → Finset ℕ) (R : ℕ → ℕ → ℝ)
    (hR : ∀ n k : ℕ, 1 ≤ k →
      R n (2^k) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) *
        (C / ((k : ℝ)*Real.log 2)))
    (hassign : ∀ n Y : ℕ, 0 < Y →
      tailWeight n Y (A n) ≤ primeBand n Y + 1 + R n Y)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ n ≥ 2^r, tailWeight n (cut r n) (A n) ≤
      2*E + Real.log (2*(r : ℝ)) + 1 + 2*(r : ℝ)*C/Real.log 2 := by
  intro n hn
  let k := Nat.log 2 n / r
  have hcut : cut r n = 2^k := rfl
  obtain ⟨hY,_,_,hJ⟩ := cutoff_properties hr hn
  have hk : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
    rw [hcut,hk0] at hY
    norm_num at hY
  have hb := primeBand_bounded hM hr hn
  have htail := hassign n (cut r n) (by omega)
  have hres := hR n k hk
  rw [← hcut] at hres
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hrat : ((Nat.log 2 n + 1 : ℕ) : ℝ) *
      (C / ((k : ℝ)*Real.log 2)) ≤ 2*(r : ℝ)*C/Real.log 2 := by
    have hJ' : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (2*(r : ℝ))*(k : ℝ) := by
      exact_mod_cast hJ
    calc
      _ ≤ ((2*(r : ℝ))*(k : ℝ)) * (C / ((k : ℝ)*Real.log 2)) :=
        mul_le_mul_of_nonneg_right hJ' (by positivity)
      _ = _ := by field_simp
  linarith

/-- Any fixed positive fraction of the binary logarithm suffices.
No density or averaging condition on the input n. -/
theorem divergence_localization_of_certificates
    (C E : ℝ) (hC : 0 ≤ C)
    (hM : ∀ N : ℕ, 2 ≤ N →
      |primePrefix N - Real.log (Real.log (N : ℝ))| ≤ E)
    (A : ℕ → Finset ℕ) (R : ℕ → ℕ → ℝ)
    (hR : ∀ n k : ℕ, 1 ≤ k →
      R n (2^k) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) *
        (C / ((k : ℝ)*Real.log 2)))
    (hassign : ∀ n Y : ℕ, 0 < Y →
      tailWeight n Y (A n) ≤ primeBand n Y + 1 + R n Y)
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun n => weight n (A n)) atTop atTop ↔
      Tendsto (fun n => shortWeight n (cut r n) (A n)) atTop atTop := by
  exact tendsto_iff_short_of_tail_bound r A _ _
    (uniform_tail_of_certificates C E hC hM A R hR hassign r hr)

#print axioms strict_prefix_mertens
#print axioms uniform_tail_of_certificates
#print axioms divergence_localization_of_certificates
#print axioms weight_split
#print axioms short_le_weight
#print axioms primeBand_eq_sub
#print axioms cutoff_properties
#print axioms primeBand_bounded
#print axioms tendsto_iff_short_of_tail_bound
end Erdos460Localization
