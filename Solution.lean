module
public import OffsetTransport
public import ErdosAverageCertificates.Main.UnconditionalAverageOrder

@[expose] public section


/-! Erdős 460: proper-only truncated reciprocal sums.
The finite translated greedy rule covers both conventions described in
the problem discussion. This is not a solution of the full truncated question. -/


open scoped BigOperators
open Filter
namespace Erdos460

open ErdosAverageCertificates

private theorem roughSet_eq (n : ℕ) :
    roughSet n = ErdosAverageCertificates.selfRoughSet n := by
  classical
  unfold roughSet ErdosAverageCertificates.selfRoughSet
  apply Finset.filter_congr
  intro m _
  unfold Rough ErdosAverageCertificates.IsRough
  rfl

private theorem rough_weight_eq (n : ℕ) :
    weight n (roughSet n) = ErdosAverageCertificates.selfRoughSum n := by
  rw [roughSet_eq]
  change ErdosAverageCertificates.shiftedWeightR n
    (ErdosAverageCertificates.selfRoughSet n) = _
  rw [← ErdosAverageCertificates.cast_shiftedWeightQ]
  rfl

private theorem proper_nonneg (n : ℕ) (A : Finset ℕ) :
    0 ≤ properWeight n A := by
  unfold properWeight weight
  exact Finset.sum_nonneg (fun _ _ ↦ by positivity)

private theorem proper_le_gap {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) (hR : roughSet n ⊆ A) :
    properWeight n A ≤ extremal n - selfRoughSum n := by
  have hsum : properWeight n A + weight n (roughSet n) = weight n A := by
    unfold properWeight weight
    exact Finset.sum_sdiff hR
  have hAdm : ErdosAverageCertificates.Admissible n A := hA
  have hExt : weight n A ≤ extremal n :=
    attainableWeight_le_extremal (n := n) (x := weight n A) ⟨A, hAdm, rfl⟩
  rw [rough_weight_eq] at hsum
  linarith

theorem proper_mean :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ (A : ℕ → Finset ℕ),
      (∀ n, Admissible n (A n) ∧ roughSet n ⊆ A n) →
      ∀ N ≥ N₀, (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ C * N := by
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := averageOrder_unconditional
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := lowerMean_unconditional
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max N₁ N₂, ?_⟩
  intro A hA N hN
  have hu := linearError_upper (h₁ N ((le_max_left _ _).trans hN))
  have hl := linearError_lower (h₂ N ((le_max_right _ _).trans hN))
  calc
    (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤
        ∑ n ∈ Finset.Icc 1 N, (extremal n - selfRoughSum n) :=
      Finset.sum_le_sum (fun n _ ↦ proper_le_gap (hA n).1 (hA n).2)
    _ = extremalPartialSum N - selfRoughPartialSum N := by
      simp only [Finset.sum_sub_distrib, extremalPartialSum, selfRoughPartialSum]
    _ ≤ (C₁ + C₂) * N := by linarith

theorem greedy_proper_bounded_subsequence :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (A : ℕ → Finset ℕ),
      (∀ n, Greedy b n (A n)) →
      ∀ K : ℕ, ∃ n ≥ K, properWeight n (A n) ≤ C := by
  obtain ⟨C, hC, N₀, hmean⟩ := proper_mean
  refine ⟨2*C+1, by positivity, ?_⟩
  intro b A hA K
  let m := max K N₀ + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hKm : K ≤ m := by dsimp [m]; omega
  have hNm : N₀ ≤ 2*m := by dsimp [m]; omega
  by_contra hn
  push_neg at hn
  have hsub : Finset.Ioc m (2*m) ⊆ Finset.Icc 1 (2*m) := by
    intro n hn'
    have h' := Finset.mem_Ioc.mp hn'
    exact Finset.mem_Icc.mpr ⟨by omega, h'.2⟩
  have hblock :
      (∑ n ∈ Finset.Ioc m (2*m), properWeight n (A n)) ≤
        ∑ n ∈ Finset.Icc 1 (2*m), properWeight n (A n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ ↦ proper_nonneg n (A n))
  have hlow : (m : ℝ) * (2*C+1) ≤
      ∑ n ∈ Finset.Ioc m (2*m), properWeight n (A n) := by
    calc
      (m : ℝ) * (2*C+1) = ∑ _n ∈ Finset.Ioc m (2*m), (2*C+1) := by
        simp [show 2*m-m=m by omega, nsmul_eq_mul] <;> ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hmem
        have hKn : K ≤ n := hKm.trans (Finset.mem_Ioc.mp hmem).1.le
        exact le_of_lt (hn n hKn)
  have hu := hmean A (fun n ↦ ⟨(hA n).1, rough_forced (hA n)⟩) (2*m) hNm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast at hu
  nlinarith

theorem greedy_proper_not_tendsto (b : Bool) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Greedy b n (A n)) :
    ¬ Tendsto (fun n ↦ properWeight n (A n)) atTop atTop := by
  intro h
  obtain ⟨C, _, hbounded⟩ := greedy_proper_bounded_subsequence
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_atTop.1 h (C+1))
  obtain ⟨n, hn, hle⟩ := hbounded b A hA K
  have hge := hK n hn
  linarith


/-- The actual truncated proper sum of the independently constructed
infinite offset rule. No finite greedy family is a parameter. -/
noncomputable def canonicalProperWeight (b : Bool) (n : ℕ) : ℝ :=
  truncatedWeight n (properOffsets n (canonicalOffsets b n))

theorem canonicalProperWeight_nonneg (b : Bool) (n : ℕ) :
    0 ≤ canonicalProperWeight b n := by
  unfold canonicalProperWeight truncatedWeight
  exact Finset.sum_nonneg (fun _ _ ↦ by positivity)

/-- A uniform linear prefix bound for the original offset rule,
valid in both conventions with the same absolute constant. -/
theorem canonical_proper_mean :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ (b : Bool) (N : ℕ), N₀ ≤ N →
      (∑ n ∈ Finset.Icc 1 N, canonicalProperWeight b n) ≤ C * N := by
  obtain ⟨C,hC,N₀,hmean⟩ := proper_mean
  refine ⟨C,hC,N₀,?_⟩
  intro b N hN
  let A : ℕ → Finset ℕ := fun n ↦ offsetPrefix n (canonicalOffsets b n)
  have hA : ∀ n, Greedy b n (A n) :=
    fun n ↦ offsetPrefix_greedy (canonicalOffsets_rule b n)
  have h := hmean A (fun n ↦ ⟨(hA n).1,rough_forced (hA n)⟩) N hN
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, properWeight n (A n) := by
      apply Finset.sum_congr rfl
      intro n _
      exact truncatedProperWeight_eq_properWeight n (canonicalOffsets b n)
    _ ≤ C*N := h

/-- Every sufficiently large dyadic interval contains a bounded proper
sum, strengthening mere existence of an unbounded subsequence of inputs. -/
theorem canonical_proper_dyadic_bounded :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ N₀ : ℕ, ∀ (b : Bool) (m : ℕ),
      N₀ ≤ m → 0 < m →
      ∃ n ∈ Finset.Ioc m (2*m), canonicalProperWeight b n ≤ B := by
  obtain ⟨C,hC,N₀,hmean⟩ := canonical_proper_mean
  refine ⟨2*C+1,by positivity,N₀,?_⟩
  intro b m hm hm0
  by_contra hn
  push_neg at hn
  have hsub : Finset.Ioc m (2*m) ⊆ Finset.Icc 1 (2*m) := by
    intro n hn'
    have h' := Finset.mem_Ioc.mp hn'
    exact Finset.mem_Icc.mpr ⟨by omega,h'.2⟩
  have hblock := Finset.sum_le_sum_of_subset_of_nonneg
    (f := canonicalProperWeight b) hsub
    (fun n _ _ ↦ canonicalProperWeight_nonneg b n)
  have hlow : (m:ℝ)*(2*C+1) ≤
      ∑ n ∈ Finset.Ioc m (2*m), canonicalProperWeight b n := by
    calc
      _ = ∑ _n ∈ Finset.Ioc m (2*m), (2*C+1) := by
        simp [show 2*m-m=m by omega,nsmul_eq_mul] <;> ring
      _ ≤ _ := Finset.sum_le_sum (fun n hmem ↦ le_of_lt (hn n hmem))
  have hu := hmean b (2*m) (by omega)
  have hmr : (0:ℝ) < m := by exact_mod_cast hm0
  push_cast at hu
  nlinarith

/-- Uniform bounded subsequences and arbitrary high excursions for
the canonical proper-only sum, with no hypotheses on greedy realization. -/
theorem canonical_proper_oscillation :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Bool) (H : ℝ) (K : ℕ),
      (∃ n ≥ K, canonicalProperWeight b n ≤ B) ∧
      (∃ n ≥ K, H < canonicalProperWeight b n) := by
  obtain ⟨B,hB,N₀,hbound⟩ := canonical_proper_dyadic_bounded
  refine ⟨B,hB,?_⟩
  intro b H K
  let m := max K N₀ + 1
  obtain ⟨n,hn,hle⟩ := hbound b m (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hnm := (Finset.mem_Ioc.mp hn).1
  refine ⟨⟨n,by dsimp [m] at hnm; omega,hle⟩,?_⟩
  exact canonical_truncatedProper_unbounded b H K

/-- The proper-only sum of the original offset sequence does not tend
to infinity; the same canonical sequence has infinite limsup. -/
theorem canonical_proper_not_tendsto (b : Bool) :
    ¬ Tendsto (canonicalProperWeight b) atTop atTop := by
  intro h
  obtain ⟨B,_,hosc⟩ := canonical_proper_oscillation
  obtain ⟨K,hK⟩ := eventually_atTop.1 (tendsto_atTop.1 h (B+1))
  obtain ⟨n,hn,hle⟩ := (hosc b 0 K).1
  have hge := hK n hn
  linarith

/-- Finite Markov estimate on the number of inputs whose canonical
proper weight exceeds a positive threshold. -/
theorem canonical_proper_exception_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ (b : Bool) (N : ℕ) (T : ℝ),
      N₀ ≤ N → 0 < T →
      (((Finset.Icc 1 N).filter (fun n ↦ T < canonicalProperWeight b n)).card : ℝ)
        ≤ C * N / T := by
  classical
  obtain ⟨C,hC,N₀,hmean⟩ := canonical_proper_mean
  refine ⟨C,hC,N₀,?_⟩
  intro b N T hN hT
  let E := (Finset.Icc 1 N).filter (fun n ↦ T < canonicalProperWeight b n)
  have hl : (E.card:ℝ)*T ≤ ∑ n ∈ E, canonicalProperWeight b n := by
    calc
      _ = ∑ _n ∈ E, T := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        exact le_of_lt (Finset.mem_filter.mp hn).2
  have hu : (∑ n ∈ E, canonicalProperWeight b n) ≤ C*N := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N, canonicalProperWeight b n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ ↦ canonicalProperWeight_nonneg b n)
      _ ≤ _ := hmean b N hN
  exact (le_div_iff₀ hT).mpr (hl.trans hu)


end Erdos460
