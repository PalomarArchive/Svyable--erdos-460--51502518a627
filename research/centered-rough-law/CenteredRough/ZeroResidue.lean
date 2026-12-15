import CenteredRough.Residues
import Mathlib.Data.Nat.Prime.Defs

open scoped BigOperators
namespace Erdos460.CenteredRough

def zeroResidue (Q : Finset ℕ) : Q → ℕ := fun _ => 0

theorem zeroResidue_mem_residueSpace (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) :
    zeroResidue Q ∈ residueSpace Q := by
  apply Fintype.mem_piFinset.mpr
  intro p
  exact Finset.mem_range.mpr (hp p.val p.property).pos

theorem zeroResidue_not_mem_roughEvent (Q : Finset ℕ) (Y a : ℕ)
    (hQ : ∀ p : ℕ, p.Prime → p ≤ Y → p ∈ Q)
    (ha : 2 ≤ a) (haY : a ≤ Y) :
    zeroResidue Q ∉ roughEvent Q a := by
  have ha1 : 1 < a := lt_of_lt_of_le (by decide : 1 < 2) ha
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (ne_of_gt ha1)
  have hple : p ≤ a := Nat.le_of_dvd (lt_trans Nat.zero_lt_one ha1) hpa
  have hpQ : p ∈ Q := hQ p hp (hple.trans haY)
  have hmod : a % p = 0 := Nat.mod_eq_zero_of_dvd hpa
  intro hx
  have hlocal := Fintype.mem_piFinset.mp hx (⟨p, hpQ⟩ : Q)
  simpa [zeroResidue, roughAllowed, hple, hmod] using hlocal

theorem exists_residue_missing_prefix (Q : Finset ℕ) (Y : ℕ)
    (hp : ∀ p ∈ Q, p.Prime)
    (hQ : ∀ p : ℕ, p.Prime → p ≤ Y → p ∈ Q) :
    ∃ x ∈ residueSpace Q, ∀ a ∈ Finset.Icc 2 Y, x ∉ roughEvent Q a := by
  refine ⟨zeroResidue Q, zeroResidue_mem_residueSpace Q hp, ?_⟩
  intro a ha
  exact zeroResidue_not_mem_roughEvent Q Y a hQ
    (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2

theorem zeroResidue_atom_probability (Q : Finset ℕ) :
    eventProbability Q {zeroResidue Q} =
      (1 : ℝ) / ∏ p : Q, (p.val : ℝ) := by
  simp [eventProbability, card_residueSpace, Nat.cast_prod]

end Erdos460.CenteredRough
