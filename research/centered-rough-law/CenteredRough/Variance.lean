import CenteredRough.Residues
import CenteredRough.WeightedCovariance
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators
namespace Erdos460.CenteredRough

noncomputable def residueAverage (Q : Finset ℕ) (f : (Q → ℕ) → ℝ) : ℝ :=
  (∑ x ∈ residueSpace Q, f x) / (residueSpace Q).card

noncomputable def eventIndicator {Q : Finset ℕ} (E : Finset (Q → ℕ)) (x : Q → ℕ) : ℝ := by
  classical
  exact if x ∈ E then 1 else 0

noncomputable def weightedCenteredTerm (Q : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) (x : Q → ℕ) : ℝ :=
  w a * (eventIndicator (roughEvent Q a) x - roughDensity Q a)

noncomputable def weightedCenteredSum (Q : Finset ℕ) (w : ℕ → ℝ) (K L : ℕ) (x : Q → ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, weightedCenteredTerm Q w (K + i + 1) x

lemma average_denominator_ne_zero (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime) :
    ((residueSpace Q).card : ℝ) ≠ 0 := by
  have hpos : 0 < (residueSpace Q).card := by
    rw [card_residueSpace]
    exact Finset.prod_pos (fun q _ => (hp q.val q.property).pos)
  exact_mod_cast Nat.ne_of_gt hpos

lemma residueAverage_const (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime) (c : ℝ) :
    residueAverage Q (fun _ => c) = c := by
  simp only [residueAverage, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (average_denominator_ne_zero Q hp)

lemma residueAverage_add (Q : Finset ℕ) (f g : (Q → ℕ) → ℝ) :
    residueAverage Q (fun x => f x + g x) = residueAverage Q f + residueAverage Q g := by
  simp only [residueAverage, Finset.sum_add_distrib, add_div]

lemma residueAverage_sub (Q : Finset ℕ) (f g : (Q → ℕ) → ℝ) :
    residueAverage Q (fun x => f x - g x) = residueAverage Q f - residueAverage Q g := by
  simp only [residueAverage, Finset.sum_sub_distrib, sub_div]

lemma residueAverage_const_mul (Q : Finset ℕ) (c : ℝ) (f : (Q → ℕ) → ℝ) :
    residueAverage Q (fun x => c * f x) = c * residueAverage Q f := by
  simp only [residueAverage, ← Finset.mul_sum]
  ring

lemma residueAverage_sum (Q : Finset ℕ) {ι : Type*} (s : Finset ι) (f : ι → (Q → ℕ) → ℝ) :
    residueAverage Q (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, residueAverage Q (f i) := by
  simp only [residueAverage, Finset.sum_div]
  rw [Finset.sum_comm]

lemma residueAverage_indicator (Q : Finset ℕ) (E : Finset (Q → ℕ)) (hE : E ⊆ residueSpace Q) :
    residueAverage Q (eventIndicator E) = eventProbability Q E := by
  classical
  have hfilter : (residueSpace Q).filter (fun x => x ∈ E) = E := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  simp only [residueAverage, eventIndicator, eventProbability, Finset.sum_boole, hfilter]

lemma residueAverage_indicator_mul (Q : Finset ℕ) (E F : Finset (Q → ℕ)) (hE : E ⊆ residueSpace Q) :
    residueAverage Q (fun x => eventIndicator E x * eventIndicator F x) = eventProbability Q (E ∩ F) := by
  classical
  have hf : (fun x => eventIndicator E x * eventIndicator F x) = eventIndicator (E ∩ F) := by
    funext x
    by_cases hx : x ∈ E <;> by_cases hy : x ∈ F <;> simp [eventIndicator, hx, hy]
  rw [hf, residueAverage_indicator Q (E ∩ F) (fun x hx => hE (Finset.mem_inter.mp hx).1)]

lemma residueAverage_event_centered_product (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime)
    (E F : Finset (Q → ℕ)) (hE : E ⊆ residueSpace Q) (hF : F ⊆ residueSpace Q) :
    residueAverage Q (fun x => (eventIndicator E x - eventProbability Q E) *
      (eventIndicator F x - eventProbability Q F)) =
      eventProbability Q (E ∩ F) - eventProbability Q E * eventProbability Q F := by
  have hexpand : (fun x => (eventIndicator E x - eventProbability Q E) *
      (eventIndicator F x - eventProbability Q F)) =
      fun x => eventIndicator E x * eventIndicator F x - eventProbability Q E * eventIndicator F x -
        eventProbability Q F * eventIndicator E x + eventProbability Q E * eventProbability Q F := by
    funext x
    ring
  rw [hexpand, residueAverage_add, residueAverage_sub, residueAverage_sub,
    residueAverage_const_mul, residueAverage_const_mul,
    residueAverage_const Q hp, residueAverage_indicator_mul Q E F hE,
    residueAverage_indicator Q E hE, residueAverage_indicator Q F hF]
  ring

lemma weightedCenteredTerm_second_moment (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime)
    (w : ℕ → ℝ) (a : ℕ) :
    residueAverage Q (fun x => weightedCenteredTerm Q w a x ^ 2) =
      w a ^ 2 * roughDensity Q a * (1 - roughDensity Q a) := by
  have hc := residueAverage_event_centered_product Q hp (roughEvent Q a) (roughEvent Q a)
    (roughEvent_subset Q a) (roughEvent_subset Q a)
  rw [Finset.inter_self, roughEvent_probability Q a hp] at hc
  have hs : residueAverage Q (fun x => (eventIndicator (roughEvent Q a) x - roughDensity Q a) ^ 2) =
      roughDensity Q a - roughDensity Q a * roughDensity Q a := by
    simpa only [pow_two] using hc
  simp only [weightedCenteredTerm, mul_pow, residueAverage_const_mul, hs]
  ring

lemma weightedCenteredTerm_cross (Q : Finset ℕ) (hp : ∀ p ∈ Q, p.Prime)
    (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    residueAverage Q (fun x => weightedCenteredTerm Q w a x * weightedCenteredTerm Q w b x) =
      (w a * roughDensity Q a) * (w b * roughDensity Q b) *
        (primeCorrelation (Q.filter (fun q => q ≤ a)) (b - a) - 1) := by
  have hc := residueAverage_event_centered_product Q hp (roughEvent Q a) (roughEvent Q b)
    (roughEvent_subset Q a) (roughEvent_subset Q b)
  rw [roughEvent_probability Q a hp, roughEvent_probability Q b hp,
    roughEvent_joint_probability Q a b hp hab] at hc
  have hexpand : (fun x => weightedCenteredTerm Q w a x * weightedCenteredTerm Q w b x) =
      fun x => (w a * w b) * ((eventIndicator (roughEvent Q a) x - roughDensity Q a) *
        (eventIndicator (roughEvent Q b) x - roughDensity Q b)) := by
    funext x
    unfold weightedCenteredTerm
    ring
  rw [hexpand, residueAverage_const_mul, hc]
  ring

lemma residueAverage_sq_add (Q : Finset ℕ) (f g : (Q → ℕ) → ℝ) :
    residueAverage Q (fun x => (f x + g x) ^ 2) =
      residueAverage Q (fun x => f x ^ 2) + residueAverage Q (fun x => g x ^ 2) +
        2 * residueAverage Q (fun x => f x * g x) := by
  have he : (fun x => (f x + g x) ^ 2) =
      fun x => f x ^ 2 + g x ^ 2 + 2 * (f x * g x) := by
    funext x
    ring
  rw [he, residueAverage_add, residueAverage_add, residueAverage_const_mul]

theorem weightedCenteredTerm_tail_cross_nonpos (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (w : ℕ → ℝ)
    (hw : Antitone w) (hw0 : ∀ a, 0 ≤ w a) (a L : ℕ) :
    residueAverage Q (fun x => weightedCenteredTerm Q w a x *
      weightedCenteredSum Q w a L x) ≤ 0 := by
  let g : ℕ → ℝ := fun h => w (a + h) * roughDensity Q (a + h)
  have hg0 : ∀ h, 0 ≤ g h := fun h =>
    mul_nonneg (hw0 _) (roughDensity_nonneg Q _ hp)
  have hg : Antitone g := by
    intro i j hij
    dsimp [g]
    exact mul_le_mul (hw (Nat.add_le_add_left hij a))
      (roughDensity_antitone Q hp (Nat.add_le_add_left hij a))
      (roughDensity_nonneg Q _ hp) (hw0 _)
  have hpfilter : ∀ p ∈ Q.filter (fun q => q ≤ a), p.Prime := by
    intro p hpQ
    exact hp p (Finset.mem_filter.mp hpQ).1
  have hrow := weighted_prime_row_nonpos (Q.filter (fun q => q ≤ a))
    hpfilter g L hg hg0
  calc
    _ = ∑ i ∈ Finset.range L,
        (w a * roughDensity Q a) * g (i + 1) *
          (primeCorrelation (Q.filter (fun q => q ≤ a)) (i + 1) - 1) := by
      simp only [weightedCenteredSum, Finset.mul_sum, residueAverage_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [weightedCenteredTerm_cross Q hp w a (a + i + 1) (by omega)]
      rw [show a + i + 1 - a = i + 1 by omega]
      simp only [g, Nat.add_assoc]
    _ = (w a * roughDensity Q a) *
        (∑ i ∈ Finset.range L, g (i + 1) *
          (primeCorrelation (Q.filter (fun q => q ≤ a)) (i + 1) - 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hw0 a) (roughDensity_nonneg Q a hp)) hrow

lemma weightedCenteredSum_succ (Q : Finset ℕ) (w : ℕ → ℝ) (K L : ℕ) :
    weightedCenteredSum Q w K (L + 1) = fun x =>
      weightedCenteredTerm Q w (K + 1) x + weightedCenteredSum Q w (K + 1) L x := by
  funext x
  unfold weightedCenteredSum
  rw [show L + 1 = 1 + L by omega, Finset.sum_range_add]
  simp only [Finset.sum_range_one, Nat.add_zero, Nat.add_assoc]

/-- Exact finite variance bound for actual residue events, with all covariance
identities discharged. No analytic sieve or infinite-space hypothesis. -/
theorem finite_centered_weighted_variance_le (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (w : ℕ → ℝ)
    (hw : Antitone w) (hw0 : ∀ a, 0 ≤ w a) (K L : ℕ) :
    residueAverage Q (fun x => weightedCenteredSum Q w K L x ^ 2) ≤
      ∑ i ∈ Finset.range L, w (K + i + 1) ^ 2 * roughDensity Q (K + i + 1) *
        (1 - roughDensity Q (K + i + 1)) := by
  induction L generalizing K with
  | zero => simp [weightedCenteredSum, residueAverage]
  | succ L ih =>
    rw [weightedCenteredSum_succ]
    have hcross := weightedCenteredTerm_tail_cross_nonpos Q hp w hw hw0 (K + 1) L
    have htail := ih (K + 1)
    calc
      _ = residueAverage Q (fun x => weightedCenteredTerm Q w (K + 1) x ^ 2) +
          residueAverage Q (fun x => weightedCenteredSum Q w (K + 1) L x ^ 2) +
          2 * residueAverage Q (fun x => weightedCenteredTerm Q w (K + 1) x *
            weightedCenteredSum Q w (K + 1) L x) :=
        residueAverage_sq_add Q _ _
      _ ≤ w (K + 1) ^ 2 * roughDensity Q (K + 1) * (1 - roughDensity Q (K + 1)) +
          ∑ i ∈ Finset.range L, w (K + 1 + i + 1) ^ 2 * roughDensity Q (K + 1 + i + 1) *
            (1 - roughDensity Q (K + 1 + i + 1)) := by
        rw [weightedCenteredTerm_second_moment Q hp w (K + 1)]
        linarith
      _ = _ := by
        rw [show L + 1 = 1 + L by omega, Finset.sum_range_add]
        simp only [Finset.sum_range_one, Nat.add_zero, Nat.add_assoc]

end Erdos460.CenteredRough
