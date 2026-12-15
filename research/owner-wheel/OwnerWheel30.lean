import OwnerWheel
import Mathlib.Data.Finset.Card

set_option warningAsError true

namespace Erdos460.HalfRough

/-!
# The 30-wheel for quarter-rough owner targets

An owner b and prime witness p generate a target a=b+2p.
If 30 divides n and a is quarter-rough past 20, both p and a
avoid 2,3,5. For an owner coprime to 30, only three of the
eight reduced classes mod 30 for p survive.

We make this a finite counting theorem: at most three targets per
complete 60-offset wheel. No asymptotic or divergence assertion.
-/

private def allowedPrimeResidues (b : ℕ) : Finset ℕ :=
  (Finset.range 30).filter (fun r =>
    r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧
      (b % 30 + 2*r) % 3 ≠ 0 ∧ (b % 30 + 2*r) % 5 ≠ 0)

/-- Exhaustive *closed finite* 30-residue computation. Eight unit classes
for b, and exactly three admissible prime classes for each. -/
private theorem finite_wheel_count :
    ∀ z : Fin 30, z.val % 2 ≠ 0 → z.val % 3 ≠ 0 → z.val % 5 ≠ 0 →
      ((Finset.range 30).filter (fun r : ℕ =>
        r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧
          (z.val + 2*r) % 3 ≠ 0 ∧ (z.val + 2*r) % 5 ≠ 0)).card = 3 := by
  decide

private theorem allowed_prime_residues_card (b : ℕ)
    (hb2 : ¬ 2 ∣ b) (hb3 : ¬ 3 ∣ b) (hb5 : ¬ 5 ∣ b) :
    (allowedPrimeResidues b).card = 3 := by
  simp only [Nat.dvd_iff_mod_eq_zero] at hb2 hb3 hb5
  have hz : (b % 30) % 2 ≠ 0 ∧ (b % 30) % 3 ≠ 0 ∧
      (b % 30) % 5 ≠ 0 := by omega
  simpa only [allowedPrimeResidues] using
    finite_wheel_count ⟨b % 30, Nat.mod_lt b (by omega)⟩ hz.1 hz.2.1 hz.2.2

private theorem owner_prime_residue {n b p : ℕ}
    (h : OwnerTarget n b p) (hn : 30 ∣ n) (ha : 20 ≤ b + 2*p) :
    p % 30 ∈ allowedPrimeResidues b := by
  have hn2 : 2 ∣ n := (by decide : 2 ∣ 30).trans hn
  have hn3 : 3 ∣ n := (by decide : 3 ∣ 30).trans hn
  have hn5 : 5 ∣ n := (by decide : 5 ∣ 30).trans hn
  have h2 := owner_wheel h (by decide : Nat.Prime 2) hn2 (by omega)
  have h3 := owner_wheel h (by decide : Nat.Prime 3) hn3 (by omega)
  have h5 := owner_wheel h (by decide : Nat.Prime 5) hn5 (by omega)
  simp only [Nat.dvd_iff_mod_eq_zero] at h2 h3 h5
  simp only [allowedPrimeResidues, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt p (by omega), ?_⟩
  omega

private def allowedOffsetResidues (b : ℕ) : Finset ℕ :=
  (allowedPrimeResidues b).image (fun r => (b + 2*r) % 60)

private theorem allowed_offset_residues_card (b : ℕ)
    (hb2 : ¬ 2 ∣ b) (hb3 : ¬ 3 ∣ b) (hb5 : ¬ 5 ∣ b) :
    (allowedOffsetResidues b).card ≤ 3 := by
  calc
    (allowedOffsetResidues b).card ≤ (allowedPrimeResidues b).card := by
      exact Finset.card_image_le
    _ = 3 := allowed_prime_residues_card b hb2 hb3 hb5

private theorem target_offset_residue {n b p : ℕ}
    (h : OwnerTarget n b p) (hn : 30 ∣ n) (ha : 20 ≤ b + 2*p) :
    (b + 2*p) % 60 ∈ allowedOffsetResidues b := by
  apply Finset.mem_image.mpr
  refine ⟨p % 30, owner_prime_residue h hn ha, ?_⟩
  omega

/-- Stronger than the 3-wheel's 12-slot spacing: each owner has at most
three target offsets per complete 60-slot wheel (rather than five).
The accepted-owner and rough-target hypotheses remain explicit. -/
theorem owner_interval_capacity_thirty {n b L U : ℕ} (A : Finset ℕ)
    (hn : 30 ∣ n)
    (hb2 : ¬ 2 ∣ b) (hb3 : ¬ 3 ∣ b) (hb5 : ¬ 5 ∣ b)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 20 ≤ a ∧
      ∃ p, OwnerTarget n b p ∧ a = b + 2*p) :
    A.card ≤ 3 * ((U-L)/60+1) := by
  classical
  let T := (Finset.range ((U-L)/60+1)).product (allowedOffsetResidues b)
  have hmap : ∀ a ∈ A, ((a-L)/60, a%60) ∈ T := by
    intro a ha
    obtain ⟨hL,hU,h20,p,hp,he⟩ := hA a ha
    change ((a-L)/60, a%60) ∈ (Finset.range ((U-L)/60+1)).product
      (allowedOffsetResidues b)
    apply Finset.mem_product.mpr
    constructor
    · simp only [Finset.mem_range]
      omega
    · rw [he]
      exact target_offset_residue hp hn (by omega)
  have hinj : ∀ a ∈ A, ∀ c ∈ A,
      ((a-L)/60, a%60) = ((c-L)/60, c%60) → a=c := by
    intro a ha c hc he
    have hL : L ≤ a := (hA a ha).1
    have hC : L ≤ c := (hA c hc).1
    have he1 : (a-L)/60 = (c-L)/60 := congrArg Prod.fst he
    have he2 : a%60 = c%60 := congrArg Prod.snd he
    omega
  have hcard : A.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun a => ((a-L)/60, a%60))
    · exact hmap
    · exact hinj
  calc
    A.card ≤ T.card := hcard
    _ = ((U-L)/60+1) * (allowedOffsetResidues b).card := by
      simp [T]
    _ ≤ ((U-L)/60+1) * 3 :=
      Nat.mul_le_mul_left _ (allowed_offset_residues_card b hb2 hb3 hb5)
    _ = 3 * ((U-L)/60+1) := Nat.mul_comm _ _

#print axioms owner_interval_capacity_thirty
end Erdos460.HalfRough
