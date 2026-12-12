import Mathlib

/-! Standalone finite transport core for the strict Chojecki forced sum.
The empirical-law argument is in RoughIncrementLaw.md, not certified here.
-/
namespace RoughIncrement

def Rough (n a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ a → ¬ p ∣ n - a

theorem shift_rough_iff (n a : ℕ) :
    Rough (n + 1) (a + 1) ↔
      Rough n a ∧ ((a + 1).Prime → ¬ (a + 1) ∣ n - a) := by
  have he : n + 1 - (a + 1) = n - a := by omega
  simp only [Rough, he]
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (by omega), fun hp => h _ hp (by omega)⟩
  · rintro ⟨h, h'⟩ p hp hpa
    by_cases e : p = a + 1
    · subst p
      exact h' hp
    · exact h p hp (by omega)

theorem composite_step (n a : ℕ) (h : ¬ (a + 1).Prime) :
    Rough (n + 1) (a + 1) ↔ Rough n a := by
  rw [shift_rough_iff]
  simp [h]

theorem expiry_iff (n a : ℕ) (h : Rough n a) :
    ¬ Rough (n + 1) (a + 1) ↔ (a + 1).Prime ∧ (a + 1) ∣ n - a := by
  classical
  rw [shift_rough_iff]
  tauto

theorem expiry_dvd_endpoint (n a : ℕ) (ha : a ≤ n) (h : Rough n a)
    (he : ¬ Rough (n + 1) (a + 1)) : (a + 1) ∣ n + 1 := by
  have hd := ((expiry_iff n a h).mp he).2
  have hsum : n + 1 = (n - a) + (a + 1) := by omega
  rw [hsum]
  exact dvd_add hd (dvd_refl _)

example : Rough 3 2 := by
  intro p hp hpa hd
  have ht := hp.two_le
  have hh : p = 2 := by omega
  subst p
  norm_num at hd

example : ¬ Rough 4 2 := by
  intro h
  exact h 2 (by decide) (by decide) (by decide)

example : Rough 2 1 := by
  intro p hp hpa
  have ht := hp.two_le
  omega

#print axioms shift_rough_iff
#print axioms composite_step
#print axioms expiry_iff
#print axioms expiry_dvd_endpoint


open scoped Classical

/-! ## Weighted boundary flux

These finite identities are unconditional. They do not assert an asymptotic
law or discharge the finite-CRT mean calculation.
-/

theorem rough_zero (n : ℕ) : Rough n 0 := by
  intro p hp hpa
  have htwo := hp.two_le
  omega

theorem rough_one (n : ℕ) : Rough n 1 := by
  intro p hp hpa
  have htwo := hp.two_le
  omega

noncomputable def chosenWeight (n a : ℕ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact if Rough n a then w a else 0

noncomputable def expiryWeight (n a : ℕ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact if Rough n a ∧ ¬ Rough (n + 1) (a + 1) then w (a + 1) else 0

noncomputable def weightedPrefix (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range D, chosenWeight n (a + 1) w

noncomputable def transportLoss (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
  weightedPrefix n D w - weightedPrefix n D (fun a => w (a + 1))

noncomputable def expiryLoss (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range D, expiryWeight n a w

noncomputable def weightedDrift (n D : ℕ) (w : ℕ → ℝ) : ℝ :=
  w 1 - transportLoss n D w - expiryLoss n D w

theorem chosenWeight_shift (n a : ℕ) (w : ℕ → ℝ) :
    chosenWeight (n + 1) (a + 1) w + expiryWeight n a w =
      chosenWeight n a (fun j => w (j + 1)) := by
  classical
  have ht : Rough (n + 1) (a + 1) → Rough n a :=
    fun h => ((shift_rough_iff n a).mp h).1
  by_cases h : Rough n a
  · by_cases h' : Rough (n + 1) (a + 1)
    · simp [chosenWeight, expiryWeight, h, h']
    · simp [chosenWeight, expiryWeight, h, h']
  · have h' : ¬ Rough (n + 1) (a + 1) := fun h' => h (ht h')
    simp [chosenWeight, expiryWeight, h, h']

theorem expiryWeight_eq_prime (n a : ℕ) (w : ℕ → ℝ) :
    expiryWeight n a w =
      if Rough n a ∧ (a + 1).Prime ∧ (a + 1) ∣ n - a
      then w (a + 1) else 0 := by
  classical
  by_cases h : Rough n a
  · simp [expiryWeight, h, expiry_iff n a h]
  · simp [expiryWeight, h]

theorem transportLoss_eq_sum (n D : ℕ) (w : ℕ → ℝ) :
    transportLoss n D w =
      ∑ a ∈ Finset.range D,
        if Rough n (a + 1) then w (a + 1) - w (a + 2) else 0 := by
  classical
  unfold transportLoss weightedPrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : Rough n (a + 1)
  · simp [chosenWeight, h, Nat.add_assoc]
  · simp [chosenWeight, h]

private theorem range_shift_sum (f : ℕ → ℝ) (D : ℕ) :
    (∑ a ∈ Finset.range D, f (a + 1)) + f 0 =
      (∑ a ∈ Finset.range D, f a) + f D := by
  induction D with
  | zero => simp
  | succ D ih =>
      simp only [Finset.sum_range_succ]
      linarith

theorem boundary_flux (n D : ℕ) (w : ℕ → ℝ) :
    weightedDrift n D w =
      weightedPrefix (n + 1) D w - weightedPrefix n D w +
        chosenWeight n D (fun a => w (a + 1)) := by
  have hs : weightedPrefix (n + 1) D w + expiryLoss n D w =
      ∑ a ∈ Finset.range D, chosenWeight n a (fun j => w (j + 1)) := by
    unfold weightedPrefix expiryLoss
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => chosenWeight_shift n a w)
  have hb := range_shift_sum (fun a => chosenWeight n a (fun j => w (j + 1))) D
  change weightedPrefix n D (fun j => w (j + 1)) +
      chosenWeight n 0 (fun j => w (j + 1)) =
      (∑ a ∈ Finset.range D, chosenWeight n a (fun j => w (j + 1))) +
        chosenWeight n D (fun j => w (j + 1)) at hb
  have hz : chosenWeight n 0 (fun j => w (j + 1)) = w 1 := by
    simp [chosenWeight, rough_zero]
  rw [hz] at hb
  unfold weightedDrift transportLoss
  linarith

private theorem range_difference_sum (f : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range M, (f (k + 1) - f k)) = f M - f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem sum_drift_eq_boundary (b D M : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range M, weightedDrift (b + k) D w) =
      weightedPrefix (b + M) D w - weightedPrefix b D w +
        ∑ k ∈ Finset.range M, chosenWeight (b + k) D (fun a => w (a + 1)) := by
  simp_rw [boundary_flux]
  rw [Finset.sum_add_distrib]
  have h := range_difference_sum (fun k => weightedPrefix (b + k) D w) M
  simpa only [Nat.add_assoc, Nat.add_zero] using
    congrArg (fun z => z + ∑ k ∈ Finset.range M,
      chosenWeight (b + k) D (fun a => w (a + 1))) h

theorem sum_drift_of_closed_prefix (b D M : ℕ) (w : ℕ → ℝ)
    (hperiod : weightedPrefix (b + M) D w = weightedPrefix b D w) :
    (∑ k ∈ Finset.range M, weightedDrift (b + k) D w) =
      ∑ k ∈ Finset.range M, chosenWeight (b + k) D (fun a => w (a + 1)) := by
  rw [sum_drift_eq_boundary, hperiod]
  ring

noncomputable def reciprocalPrefix (n D : ℕ) : ℝ :=
  weightedPrefix n D (fun a => 1 / (a : ℝ))

noncomputable def reciprocalDrift (n D : ℕ) : ℝ :=
  weightedDrift n D (fun a => 1 / (a : ℝ))

theorem reciprocal_boundary_flux (n D : ℕ) :
    reciprocalDrift n D =
      reciprocalPrefix (n + 1) D - reciprocalPrefix n D +
        if Rough n D then 1 / ((D : ℝ) + 1) else 0 := by
  classical
  simpa [reciprocalDrift, reciprocalPrefix, chosenWeight, Nat.cast_add, Nat.cast_one]
    using boundary_flux n D (fun a => 1 / (a : ℝ))

theorem cutoff_one_control (n : ℕ) : reciprocalDrift n 1 = 1 / 2 := by
  norm_num [reciprocalDrift, weightedDrift, transportLoss, weightedPrefix,
    expiryLoss, expiryWeight, chosenWeight, rough_zero, rough_one]

theorem weightedPrefix_succ (n D : ℕ) (w : ℕ → ℝ) :
    weightedPrefix n (D + 1) w =
      weightedPrefix n D w + chosenWeight n (D + 1) w := by
  simp [weightedPrefix, Finset.sum_range_succ]

theorem rough_last (n : ℕ) (hn : 1 ≤ n) : Rough n (n - 1) := by
  intro p hp hpa hd
  have he : n - (n - 1) = 1 := by omega
  rw [he] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

noncomputable def fullForced (n : ℕ) : ℝ :=
  reciprocalPrefix n (n - 1)

theorem full_increment_eq_drift (n : ℕ) (hn : 2 ≤ n) :
    fullForced (n + 1) - fullForced n = reciprocalDrift n (n - 1) := by
  have hidx : n - 1 + 1 = n := by omega
  have hidx' : n + 1 - 1 = n := by omega
  have hnext := weightedPrefix_succ (n + 1) (n - 1) (fun a => 1 / (a : ℝ))
  rw [hidx] at hnext
  have hr : Rough (n + 1) n := by
    simpa only [hidx'] using rough_last (n + 1) (by omega)
  have hu : chosenWeight (n + 1) n (fun a => 1 / (a : ℝ)) = 1 / (n : ℝ) := by
    simp [chosenWeight, hr]
  rw [hu] at hnext
  have hf := boundary_flux n (n - 1) (fun a => 1 / (a : ℝ))
  have hu' : chosenWeight n (n - 1) (fun a => 1 / ((a + 1 : ℕ) : ℝ)) =
      1 / (n : ℝ) := by
    simp [chosenWeight, rough_last n (by omega), hidx]
  rw [hu'] at hf
  change weightedPrefix (n + 1) (n + 1 - 1) (fun a => 1 / (a : ℝ)) -
      weightedPrefix n (n - 1) (fun a => 1 / (a : ℝ)) =
      weightedDrift n (n - 1) (fun a => 1 / (a : ℝ))
  rw [hidx']
  linarith

#print axioms chosenWeight_shift
#print axioms expiryWeight_eq_prime
#print axioms transportLoss_eq_sum
#print axioms boundary_flux
#print axioms sum_drift_eq_boundary
#print axioms sum_drift_of_closed_prefix
#print axioms reciprocal_boundary_flux
#print axioms cutoff_one_control
#print axioms full_increment_eq_drift

end RoughIncrement
