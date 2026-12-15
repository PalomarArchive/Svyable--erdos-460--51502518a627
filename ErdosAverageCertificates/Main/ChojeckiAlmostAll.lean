module
public import ErdosAverageCertificates.Main.ConditionalFullVariance
public import ErdosAverageCertificates.Main.UnconditionalAverageOrder

@[expose] public section

/-!
# Erdős #460: the Chojecki forced sum, average, and almost-all steering

Exact labels.

* `chojeckiF n` is Chojecki's forced rough sum
  `f(n) = ∑ a < n, P⁻(n-a) > a, 1/a`, written in the translated
  coordinates of this repository: with `m = n - a` it is exactly
  `selfRoughSum n`.  Every such offset is forced in either greedy
  convention, so a pointwise divergence theorem for `f` would settle
  the anchored problem; no such pointwise theorem is proved here.
* The average `(1/N) ∑_{n ≤ N} f(n) ~ e^{-γ} log log N` is already
  unconditional in this repository (`lowerMean_unconditional`, the
  Eric Li average-order port); `chojecki_average_unconditional` only
  restates it in Chojecki coordinates.  No new analytic priority is
  claimed for the average.
* The almost-all conclusion below is **conditional**: it assumes the
  two remaining variance inputs of `ConditionalFullVariance`
  (transition band and shifted-prime tail) with constants independent
  of `N`.  The fixed-power input is discharged unconditionally here for fixed
  `Y₀` (constant depends on `Y₀`; Li's growing-`Y₀` uniform estimate
  is not discharged).  Li already proves almost-all normal order in
  the literature, so density-one divergence is not new mathematics;
  the new content is Lean assembly.
  A written log-shell variance proof exists in
  `research/FullVarianceLogShells.md`; it is not Lean-checked, and
  this module does not import or assert it.
* Nothing here proves `f(n) → ∞` for every `n`, and nothing here
  disproves it.  The pointwise wall is unchanged: lower-bound sieves
  need rough numbers in stretches shorter than the prime cutoff.
-/

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

/-- Chojecki's forced rough sum `f(n)`, in translated coordinates. -/
def chojeckiF (n : ℕ) : ℝ :=
  selfRoughSum n

theorem chojeckiF_eq_fullRoughSumR (n : ℕ) :
    chojeckiF n = fullRoughSumR n := by
  simp [chojeckiF, selfRoughSum, ← fullRoughSumR_eq_selfRoughSumQ]

/-- Offset-coordinate form: `f(n) = ∑_{0 < a < n, P⁻(n-a) > a} 1/a`,
with the repository convention that `1` is rough at every cutoff. -/
theorem chojeckiF_eq_sum_offsets (n : ℕ) :
    chojeckiF n = ∑ a ∈ fullRoughDistances n, 1 / (a : ℝ) := by
  rw [chojeckiF_eq_fullRoughSumR, fullRoughSumR,
    roughTailQ_zero_eq_sum_fullRoughDistances]
  simp [Rat.cast_sum]

theorem chojeckiF_nonneg (n : ℕ) : 0 ≤ chojeckiF n := by
  rw [chojeckiF_eq_sum_offsets]
  exact Finset.sum_nonneg fun a _ ↦ by positivity

/-- Boundary control: the empty offset range contributes nothing. -/
theorem chojeckiF_one : chojeckiF 1 = 0 := by
  rw [chojeckiF_eq_sum_offsets]
  have hset : fullRoughDistances 1 = ∅ := by
    ext a
    simp only [mem_fullRoughDistances, Finset.notMem_empty, iff_false]
    omega
  rw [hset]
  simp

/-- Positive control: at `n = 2` the single offset `a = 1` is forced. -/
theorem chojeckiF_two : chojeckiF 2 = 1 := by
  rw [chojeckiF_eq_sum_offsets]
  have hset : fullRoughDistances 2 = {1} := by
    ext a
    simp only [mem_fullRoughDistances, Finset.mem_singleton]
    constructor
    · rintro ⟨ha0, ha2, -⟩
      omega
    · rintro rfl
      exact ⟨by norm_num, by norm_num, one_isRough 1⟩
  rw [hset]
  simp

/-- The average of Chojecki's `f` is unconditional in this repository:
`∑_{n ≤ N} f(n) = e^{-γ} N log log N + O(N)`.  This is a restatement
of `lowerMean_unconditional` (Li's average-order theorem, ported);
it is not a pointwise statement. -/
theorem chojecki_average_unconditional :
    HasLinearError (fun N ↦ ∑ n ∈ Finset.Icc 1 N, chojeckiF n)
      erdosAverageMainTerm :=
  lowerMean_unconditional

/-- Harmonic bound for a fixed-power piece. -/
def harmonicBound (Y₀ : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 Y₀, 1 / (d : ℝ)

theorem harmonicBound_nonneg (Y₀ : ℕ) : 0 ≤ harmonicBound Y₀ :=
  Finset.sum_nonneg fun d _ ↦ by positivity

theorem harmonicBound_zero : harmonicBound 0 = 0 := by
  simp [harmonicBound]

theorem fixedPowerPieceR_nonneg_le (Y₀ n : ℕ) :
    0 ≤ fixedPowerPieceR Y₀ n ∧
      fixedPowerPieceR Y₀ n ≤ harmonicBound Y₀ := by
  have hterm : ∀ d ∈ Finset.Ioc 0 Y₀,
      0 ≤ ((roughIndicatorQ n d / (d : ℚ) : ℚ) : ℝ) ∧
        ((roughIndicatorQ n d / (d : ℚ) : ℚ) : ℝ) ≤ 1 / (d : ℝ) := by
    intro d _
    by_cases hrough : IsRough (n - d) d <;>
      simp [roughIndicatorQ, hrough]
  constructor
  · rw [fixedPowerPieceR, fixedPowerPieceQ, Rat.cast_sum]
    exact Finset.sum_nonneg fun d hd ↦ (hterm d hd).1
  · rw [fixedPowerPieceR, fixedPowerPieceQ, Rat.cast_sum, harmonicBound]
    exact Finset.sum_le_sum fun d hd ↦ (hterm d hd).2

/-- Variance of a uniformly bounded nonnegative function on `(N, 2N]`
is at most `B²N`.  This is the only variance input that is free. -/
theorem dyadicVariance_le_of_nonneg_le {N : ℕ} (hN : 0 < N)
    {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n ∈ dyadicInterval N, 0 ≤ f n ∧ f n ≤ B) :
    dyadicVariance N f ≤ B ^ 2 * N := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hmean : 0 ≤ dyadicMean N f ∧ dyadicMean N f ≤ B := by
    constructor
    · rw [dyadicMean]
      exact div_nonneg
        (Finset.sum_nonneg fun n hn ↦ (hf n hn).1) hNreal.le
    · rw [dyadicMean, div_le_iff₀ hNreal]
      calc
        ∑ n ∈ dyadicInterval N, f n
            ≤ ∑ _n ∈ dyadicInterval N, B :=
          Finset.sum_le_sum fun n hn ↦ (hf n hn).2
        _ = B * N := by
          simp [card_dyadicInterval, nsmul_eq_mul, mul_comm]
  calc
    dyadicVariance N f
        ≤ ∑ _n ∈ dyadicInterval N, B ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [sq_le_sq]
      rw [abs_of_nonneg hB]
      exact abs_le.mpr ⟨by linarith [(hf n hn).1],
        by linarith [(hf n hn).2]⟩
    _ = B ^ 2 * N := by
      simp [card_dyadicInterval, nsmul_eq_mul, mul_comm]

/-- The fixed-power variance input of `ConditionalFullVariance` holds
unconditionally, with the explicit constant `(∑_{d ≤ Y₀} 1/d)²`.
The transition-band and shifted-prime inputs are not discharged. -/
theorem fixedPowerVarianceInput_unconditional (N Y₀ : ℕ) :
    FixedPowerVarianceInput N Y₀ ((harmonicBound Y₀) ^ 2) := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dyadicVariance, dyadicInterval]
  · exact dyadicVariance_le_of_nonneg_le hN (harmonicBound_nonneg Y₀)
      fun n _ ↦ fixedPowerPieceR_nonneg_le Y₀ n

/-- Finite Chebyshev bound for the low exceptional set on `(N, 2N]`. -/
theorem card_low_lt_le {N : ℕ} {f : ℕ → ℝ} {t : ℝ} (ht : 0 < t) :
    (((dyadicInterval N).filter
        fun n ↦ f n < dyadicMean N f - t).card : ℝ) ≤
      dyadicVariance N f / t ^ 2 := by
  have hsubset :
      (dyadicInterval N).filter (fun n ↦ f n < dyadicMean N f - t) ⊆
        exceptionalSet (dyadicInterval N) f (dyadicMean N f) t := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [exceptionalSet, Finset.mem_filter]
    refine ⟨hn.1, ?_⟩
    exact lt_abs.mpr (Or.inr (by linarith [hn.2]))
  calc
    (((dyadicInterval N).filter
          fun n ↦ f n < dyadicMean N f - t).card : ℝ)
        ≤ ((exceptionalSet (dyadicInterval N) f
            (dyadicMean N f) t).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    _ ≤ (∑ n ∈ dyadicInterval N, (f n - dyadicMean N f) ^ 2) / t ^ 2 :=
      exceptionalCard_le_sum_sq_div _ _ _ _ ht
    _ = dyadicVariance N f / t ^ 2 := rfl

private theorem sum_Icc_one_eq_Ioc_zero (f : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, f n = ∑ n ∈ Finset.Ioc 0 M, f n := by
  congr 1

/-- Dyadic mean lower bound from the unconditional average:
the mean of `f` on `(N, 2N]` is at least `e^{-γ} log log N - C`
for all large `N`, with one absolute constant `C`. -/
theorem dyadicMean_chojecki_lower :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log N) - C ≤
        dyadicMean N chojeckiF := by
  obtain ⟨C, hC, N₀, hmean⟩ := lowerMean_unconditional
  refine ⟨3 * C, max N₀ 3, fun N hN ↦ ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left N₀ 3).trans hN
  have hN3 : 3 ≤ N := (le_max_right N₀ 3).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hloglog_mono :
      Real.log (Real.log N) ≤ Real.log (Real.log (2 * N)) := by
    apply Real.log_le_log hlogN
    apply Real.log_le_log hNpos
    have : (N : ℝ) ≤ 2 * N := by linarith
    simpa using this
  have hsum :
      ∑ n ∈ dyadicInterval N, chojeckiF n =
        selfRoughPartialSum (2 * N) - selfRoughPartialSum N := by
    rw [dyadicInterval, selfRoughPartialSum, selfRoughPartialSum,
      sum_Icc_one_eq_Ioc_zero, sum_Icc_one_eq_Ioc_zero]
    have hsplit := Finset.sum_Ioc_consecutive chojeckiF
      (Nat.zero_le N) (by omega : N ≤ 2 * N)
    have hfun : (fun n ↦ selfRoughSum n) = chojeckiF := rfl
    rw [hfun] at *
    linarith [hsplit]
  have hupper := linearError_upper (hmean N hN₀)
  have hlower := linearError_lower
    (hmean (2 * N) (hN₀.trans (by omega)))
  have hexp : 0 < Real.exp (-Real.eulerMascheroniConstant) :=
    Real.exp_pos _
  have hmain :
      Real.exp (-Real.eulerMascheroniConstant) * N *
          Real.log (Real.log N) ≤
        erdosAverageMainTerm (2 * N) - erdosAverageMainTerm N := by
    rw [erdosAverageMainTerm, erdosAverageMainTerm]
    have hcast : ((2 * N : ℕ) : ℝ) = 2 * N := by push_cast; ring
    rw [hcast]
    have hfactor :
        Real.exp (-Real.eulerMascheroniConstant) * (2 * N) *
              Real.log (Real.log (2 * N)) -
            Real.exp (-Real.eulerMascheroniConstant) * N *
              Real.log (Real.log N) =
          Real.exp (-Real.eulerMascheroniConstant) * N *
            (2 * Real.log (Real.log (2 * N)) -
              Real.log (Real.log N)) := by ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (mul_pos hexp hNpos).le
    linarith [hloglog_mono]
  have hsum_lower :
      N * (Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log N) - 3 * C) ≤
        ∑ n ∈ dyadicInterval N, chojeckiF n := by
    rw [hsum]
    have h2N : ((2 * N : ℕ) : ℝ) = 2 * N := by push_cast; ring
    nlinarith [hmain, hupper, hlower, hC, hNpos, h2N]
  rw [dyadicMean, le_div_iff₀ hNpos]
  calc
    (Real.exp (-Real.eulerMascheroniConstant) *
          Real.log (Real.log N) - 3 * C) * N
        = N * (Real.exp (-Real.eulerMascheroniConstant) *
            Real.log (Real.log N) - 3 * C) := by ring
    _ ≤ ∑ n ∈ dyadicInterval N, chojeckiF n := hsum_lower

/-- Conditional almost-all divergence of Chojecki's `f`.

Assume the transition-band and shifted-prime variance inputs hold
with constants `Ctr`, `Cprime` independent of `N` (the fixed-power
input is discharged above).  Then for all large `N`, all but
`O(N / (log log N)²)` integers `n ∈ (N, 2N]` satisfy
`f(n) ≥ (e^{-γ}/2) log log N`; in particular `f(n) → ∞` along a
density-one set of `n`, conditional on those two inputs.

This is not a pointwise theorem and does not settle Erdős #460. -/
theorem chojecki_almostAll_of_variance_inputs {Y₀ : ℕ}
    {Ctr Cprime : ℝ} (_hCtr : 0 ≤ Ctr) (_hCprime : 0 ≤ Cprime) :
    ∃ K : ℝ, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      TransitionVarianceInput N Y₀ Ctr →
      ShiftedPrimeVarianceInput N Cprime →
      (((dyadicInterval N).filter fun n ↦
          chojeckiF n <
            (Real.exp (-Real.eulerMascheroniConstant) / 2) *
              Real.log (Real.log N)).card : ℝ) ≤
        K * N / (Real.log (Real.log N)) ^ 2 := by
  obtain ⟨Cmean, Nmean, hmean⟩ := dyadicMean_chojecki_lower
  have hexp : 0 < Real.exp (-Real.eulerMascheroniConstant) :=
    Real.exp_pos _
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (Real.log N)) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨Nlog, hNlog⟩ := Filter.eventually_atTop.mp
    (htend.eventually_ge_atTop
      (max 1 (4 * Cmean / Real.exp (-Real.eulerMascheroniConstant))))
  let K₀ : ℝ :=
    3 * (harmonicBound Y₀) ^ 2 + 3 * Ctr + 6 * Cprime + 6
  refine ⟨K₀ / (Real.exp (-Real.eulerMascheroniConstant) / 4) ^ 2,
    max (max Nmean Nlog) (max 1 (Y₀ ^ 2)), fun N hN htr hprime ↦ ?_⟩
  have hNmean : Nmean ≤ N :=
    ((le_max_left Nmean Nlog).trans (le_max_left _ _)).trans hN
  have hNlog' : Nlog ≤ N :=
    ((le_max_right Nmean Nlog).trans (le_max_left _ _)).trans hN
  have hN1 : 1 ≤ N :=
    ((le_max_left 1 (Y₀ ^ 2)).trans (le_max_right _ _)).trans hN
  have hNY₀ : Y₀ ^ 2 ≤ N :=
    ((le_max_right 1 (Y₀ ^ 2)).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set L : ℝ := Real.log (Real.log N) with hLdef
  have hLge := hNlog N hNlog'
  have hL1 : 1 ≤ L := (le_max_left 1 _).trans hLge
  have hLpos : 0 < L := by linarith
  have hCmean_le : Cmean ≤
      Real.exp (-Real.eulerMascheroniConstant) * L / 4 := by
    have h := (le_max_right 1
      (4 * Cmean / Real.exp (-Real.eulerMascheroniConstant))).trans hLge
    rw [div_le_iff₀ hexp] at h
    linarith
  have hY₀sqrt : Y₀ ≤ Nat.sqrt (2 * N) := by
    rw [Nat.le_sqrt]
    nlinarith [hNY₀]
  have hvar :
      dyadicVariance N chojeckiF ≤ K₀ * N := by
    have h := conditionalFullVariance_selfRoughSum (N := N) (Y₀ := Y₀)
      hN1 hY₀sqrt (fixedPowerVarianceInput_unconditional N Y₀)
      htr hprime
    have hfun : chojeckiF = fun n ↦ (selfRoughSumQ n : ℝ) := rfl
    rw [hfun]
    exact h
  have hmeanN := hmean N hNmean
  set t : ℝ :=
    Real.exp (-Real.eulerMascheroniConstant) * L / 4 with htdef
  have htpos : 0 < t := by rw [htdef]; positivity
  have hsubset :
      (dyadicInterval N).filter (fun n ↦
          chojeckiF n <
            (Real.exp (-Real.eulerMascheroniConstant) / 2) * L) ⊆
        (dyadicInterval N).filter
          (fun n ↦ chojeckiF n < dyadicMean N chojeckiF - t) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hthreshold :
        (Real.exp (-Real.eulerMascheroniConstant) / 2) * L ≤
          dyadicMean N chojeckiF - t := by
      rw [htdef]
      linarith [hmeanN, hCmean_le]
    exact hn.2.trans_le hthreshold
  calc
    (((dyadicInterval N).filter fun n ↦
          chojeckiF n <
            (Real.exp (-Real.eulerMascheroniConstant) / 2) *
              Real.log (Real.log N)).card : ℝ)
        ≤ (((dyadicInterval N).filter
            fun n ↦ chojeckiF n <
              dyadicMean N chojeckiF - t).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    _ ≤ dyadicVariance N chojeckiF / t ^ 2 :=
      card_low_lt_le htpos
    _ ≤ (K₀ * N) / t ^ 2 :=
      div_le_div_of_nonneg_right hvar (by positivity)
    _ = (K₀ / (Real.exp (-Real.eulerMascheroniConstant) / 4) ^ 2) *
          N / L ^ 2 := by
      rw [htdef]
      field_simp [hLpos.ne', hexp.ne']

end

end ErdosAverageCertificates
