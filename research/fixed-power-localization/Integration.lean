import FixedPowerLocalCore
import Finite
import ErdosAverageCertificates.Certificates.PowerTail
import ErdosAverageCertificates.Analytic.MertensBridge

set_option warningAsError true
open Filter
namespace Erdos460
open Erdos460Localization

/-- The inclusive paper prefix is exactly our strict prefix at N+1. -/
theorem localization_prime_prefix (N : ℕ) :
    primePrefix (N+1) = ErdosAverageCertificates.primeReciprocalSum N := by
  unfold primePrefix ErdosAverageCertificates.primeReciprocalSum
  congr 1
  ext p
  simp only [Nat.mem_primesBelow, ErdosAverageCertificates.mem_primesUpTo]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨hp,by omega⟩
  · rintro ⟨hp,h⟩
    exact ⟨by omega,hp⟩

/-- Full admissible mass differs from its short dyadic-power prefix by an
eventually bounded quantity. The constant is independent of the family.
No additional analytic hypothesis is introduced. -/
theorem fixed_power_tail_uniform (r : ℕ) (hr : 1 ≤ r) :
    ∃ B : ℝ, ∀ n ≥ 2^r, ∀ A : Finset ℕ, Admissible n A →
      Erdos460Localization.tailWeight n (cut r n) A ≤ B := by
  obtain ⟨C,hC,hS⟩ := ErdosAverageCertificates.exists_crudeIntervalSieve_absoluteConstant
  obtain ⟨E,hE⟩ := ErdosAverageCertificates.primeReciprocalSum_loglog_bounded
  have hm : ∀ N : ℕ, 2 ≤ N →
      |primePrefix N - Real.log (Real.log (N : ℝ))| ≤ E+1 := by
    apply strict_prefix_mertens
    intro N hN
    rw [localization_prime_prefix]
    exact hE N hN
  refine ⟨2*(E+1) + Real.log (2*(r : ℝ)) + 1 + 2*(r : ℝ)*C/Real.log 2, ?_⟩
  intro n hn A ha
  let F : ℕ → Finset ℕ := fun j => if j = n then A else ∅
  have hF (j : ℕ) : ErdosAverageCertificates.Admissible j (F j) := by
    by_cases h : j = n
    · subst j
      simpa [F] using (show ErdosAverageCertificates.Admissible n A from ha)
    · rw [show F j = ∅ by simp [F,h]]
      exact ErdosAverageCertificates.empty_admissible j
  have h := uniform_tail_of_certificates C (E+1) hC.le hm F
    ErdosAverageCertificates.roughPowerResidualR
    (fun j k hk => ErdosAverageCertificates.roughPowerResidual_dyadic_le
      hC.le hS (n := j) hk)
    (fun j Y hY => by
      have ht := ErdosAverageCertificates.powerTailWeightR_le_primeSum_add_small_add_residual
        (hF j) hY
      have hs := ErdosAverageCertificates.primesBelow_card_div_self_le_one hY
      change tailWeight j Y (F j) ≤ primeBand j Y +
        ((Y.primesBelow.card : ℕ) : ℝ)/Y + ErdosAverageCertificates.roughPowerResidualR j Y at ht
      linarith)
    r hr n hn
  simpa [F] using h

/-- The exact full finite greedy question reduces, in both directions, to
any fixed positive dyadic-power cutoff. Works in both initial conventions. -/
theorem greedy_fixed_power_iff (b : Bool) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Greedy b n (A n)) (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun n => Erdos460.weight n (A n)) atTop atTop ↔
      Tendsto (fun n => shortWeight n (cut r n) (A n)) atTop atTop := by
  obtain ⟨B,hB⟩ := fixed_power_tail_uniform r hr
  exact tendsto_iff_short_of_tail_bound r A B (2^r)
    (fun n hn => hB n hn (A n) (hA n).1)

/-- The rough-only question also localizes in both directions, without
confusing it with the full greedy question. -/
theorem rough_fixed_power_iff (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun n => Erdos460.weight n (roughSet n)) atTop atTop ↔
      Tendsto (fun n => shortWeight n (cut r n) (roughSet n)) atTop atTop := by
  obtain ⟨B,hB⟩ := fixed_power_tail_uniform r hr
  apply tendsto_iff_short_of_tail_bound r roughSet B (2^r)
  intro n hn
  apply hB n hn
  obtain ⟨A,hA⟩ := greedy_exists true n
  have hsub := rough_forced hA
  refine ⟨hsub.trans hA.1.1,?_⟩
  intro a ha c hc hne
  exact hA.1.2 (hsub ha) (hsub hc) hne

#print axioms localization_prime_prefix
#print axioms fixed_power_tail_uniform
#print axioms greedy_fixed_power_iff
#print axioms rough_fixed_power_iff
end Erdos460
