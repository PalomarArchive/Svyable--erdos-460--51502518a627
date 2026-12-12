import CenteredRough.DivisorPrefix
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators
namespace Erdos460.CenteredRough

theorem sum_mul_nonpos_of_prefix_nonpos (c g : ℕ → ℝ) (n : ℕ)
    (hc : ∀ k ≤ n, (∑ i ∈ Finset.range k, c i) ≤ 0)
    (hg : Antitone g) (hg0 : ∀ i, 0 ≤ g i) :
    (∑ i ∈ Finset.range n, g i * c i) ≤ 0 := by
  have hparts := Finset.sum_range_by_parts g c n
  simp only [smul_eq_mul] at hparts
  rw [hparts]
  apply sub_nonpos.mpr
  apply (mul_nonpos_of_nonneg_of_nonpos (hg0 _) (hc n le_rfl)).trans
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hg (Nat.le_succ i)))
    (hc (i + 1) (by have := Finset.mem_range.mp hi; omega))

theorem weighted_kernel_row_nonpos (C g : ℕ → ℝ) (n : ℕ)
    (hC : ∀ H ≤ n, (∑ h ∈ Finset.range H, C (h + 1)) ≤ (H : ℝ))
    (hg : Antitone g) (hg0 : ∀ h, 0 ≤ g h) :
    (∑ h ∈ Finset.range n, g (h + 1) * (C (h + 1) - 1)) ≤ 0 := by
  apply sum_mul_nonpos_of_prefix_nonpos (fun h => C (h + 1) - 1)
    (fun h => g (h + 1)) n
  · intro H hH
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact sub_nonpos.mpr (hC H hH)
  · intro a b hab
    exact hg (Nat.add_le_add_right hab 1)
  · intro h
    exact hg0 _

theorem offDiagonal_nonpos (C : ℕ → ℕ → ℝ) (u v : ℕ → ℝ)
    (start length : ℕ)
    (hC : ∀ i < length, ∀ H ≤ length - 1 - i,
      (∑ h ∈ Finset.range H, C (start + i) (h + 1)) ≤ (H : ℝ))
    (hu : ∀ i, 0 ≤ u i) (hv : Antitone v) (hv0 : ∀ i, 0 ≤ v i) :
    (∑ i ∈ Finset.range length, ∑ h ∈ Finset.range (length - 1 - i),
      u (start + i) * v (start + i + h + 1) *
        (C (start + i) (h + 1) - 1)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  have hrow := weighted_kernel_row_nonpos (C (start + i))
    (fun h => v (start + i + h)) (length - 1 - i)
    (hC i (Finset.mem_range.mp hi))
    (fun a b hab => hv (Nat.add_le_add_left hab _))
    (fun h => hv0 _)
  have hscaled := mul_nonpos_of_nonneg_of_nonpos (hu (start + i)) hrow
  simpa only [Finset.mul_sum, Nat.add_assoc, mul_assoc] using hscaled

theorem weighted_prime_row_nonpos (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (g : ℕ → ℝ) (n : ℕ)
    (hg : Antitone g) (hg0 : ∀ h, 0 ≤ g h) :
    (∑ h ∈ Finset.range n, g (h + 1) *
      (primeCorrelation Q (h + 1) - 1)) ≤ 0 :=
  weighted_kernel_row_nonpos (primeCorrelation Q) g n
    (fun H _ => primeCorrelation_prefix_range_le Q hp H) hg hg0

theorem prime_offDiagonal_nonpos (Q : ℕ → Finset ℕ)
    (hp : ∀ i, ∀ p ∈ Q i, p.Prime) (u v : ℕ → ℝ)
    (start length : ℕ) (hu : ∀ i, 0 ≤ u i)
    (hv : Antitone v) (hv0 : ∀ i, 0 ≤ v i) :
    (∑ i ∈ Finset.range length, ∑ h ∈ Finset.range (length - 1 - i),
      u (start + i) * v (start + i + h + 1) *
      (primeCorrelation (Q (start + i)) (h + 1) - 1)) ≤ 0 :=
  offDiagonal_nonpos (fun i => primeCorrelation (Q i)) u v start length
    (fun i _ H _ => primeCorrelation_prefix_range_le (Q (start + i)) (hp _) H)
    hu hv hv0

end Erdos460.CenteredRough
