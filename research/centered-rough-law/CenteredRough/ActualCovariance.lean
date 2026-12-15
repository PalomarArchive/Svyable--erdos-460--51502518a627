import CenteredRough.Residues
import CenteredRough.WeightedCovariance

open scoped BigOperators
namespace Erdos460.CenteredRough

theorem roughEvent_weighted_offDiagonal_nonpos (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (w : ℕ → ℝ)
    (hw : Antitone w) (hw0 : ∀ a, 0 ≤ w a) (start length : ℕ) :
    (∑ i ∈ Finset.range length, ∑ h ∈ Finset.range (length - 1 - i),
      w (start + i) * w (start + i + h + 1) *
        (eventProbability Q (roughEvent Q (start + i) ∩ roughEvent Q (start + i + h + 1)) -
          eventProbability Q (roughEvent Q (start + i)) *
            eventProbability Q (roughEvent Q (start + i + h + 1)))) ≤ 0 := by
  let g : ℕ → ℝ := fun a => w a * roughDensity Q a
  let cuts : ℕ → Finset ℕ := fun a => Q.filter (fun p => p ≤ a)
  have hg0 : ∀ a, 0 ≤ g a := fun a =>
    mul_nonneg (hw0 a) (roughDensity_nonneg Q a hp)
  have hg : Antitone g := by
    intro a b hab
    dsimp [g]
    exact mul_le_mul (hw hab) (roughDensity_antitone Q hp hab)
      (roughDensity_nonneg Q b hp) (hw0 a)
  have hcuts : ∀ a, ∀ p ∈ cuts a, p.Prime := by
    intro a p hpa
    exact hp p (Finset.mem_filter.mp hpa).1
  have hbound := prime_offDiagonal_nonpos cuts hcuts g g start length hg0 hg hg0
  calc
    _ = ∑ i ∈ Finset.range length, ∑ h ∈ Finset.range (length - 1 - i),
        g (start + i) * g (start + i + h + 1) *
          (primeCorrelation (cuts (start + i)) (h + 1) - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro h hh
      rw [roughEvent_probability Q (start + i) hp,
        roughEvent_probability Q (start + i + h + 1) hp,
        roughEvent_joint_probability Q (start + i) (start + i + h + 1) hp (by omega)]
      rw [show start + i + h + 1 - (start + i) = h + 1 by omega]
      dsimp [g, cuts]
      ring
    _ ≤ 0 := hbound

end Erdos460.CenteredRough
