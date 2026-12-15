import CenteredRough.DivisorPrefix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators
namespace Erdos460.CenteredRough

def roughAllowed (q a : ℕ) : Finset ℕ :=
  if q ≤ a then (Finset.range q).erase (a % q) else Finset.range q

def residueSpace (Q : Finset ℕ) : Finset (Q → ℕ) :=
  Fintype.piFinset (fun q : Q => Finset.range q.val)

def roughEvent (Q : Finset ℕ) (a : ℕ) : Finset (Q → ℕ) :=
  Fintype.piFinset (fun q : Q => roughAllowed q.val a)

noncomputable def localDensity (q a : ℕ) : ℝ :=
  if q ≤ a then ((q : ℝ) - 1) / q else 1

noncomputable def roughDensity (Q : Finset ℕ) (a : ℕ) : ℝ :=
  ∏ q ∈ Q, localDensity q a

noncomputable def eventProbability (Q : Finset ℕ) (E : Finset (Q → ℕ)) : ℝ :=
  (E.card : ℝ) / (residueSpace Q).card

lemma roughEvent_subset (Q : Finset ℕ) (a : ℕ) :
    roughEvent Q a ⊆ residueSpace Q := by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro q
  have h := Fintype.mem_piFinset.mp hx q
  by_cases hqa : q.val ≤ a
  · exact Finset.mem_of_mem_erase (by simpa [roughAllowed, hqa] using h)
  · simpa [roughAllowed, hqa] using h

lemma card_residueSpace (Q : Finset ℕ) :
    (residueSpace Q).card = ∏ q : Q, q.val := by
  simp [residueSpace, Fintype.card_piFinset]

lemma card_roughAllowed (q a : ℕ) (hq : 0 < q) :
    (roughAllowed q a).card = if q ≤ a then q - 1 else q := by
  by_cases hqa : q ≤ a
  · simp [roughAllowed, hqa, Finset.card_erase_of_mem,
      Finset.mem_range.mpr (Nat.mod_lt a hq)]
  · simp [roughAllowed, hqa]

lemma localDensity_eq_count (q a : ℕ) (hq : 0 < q) :
    ((roughAllowed q a).card : ℝ) / q = localDensity q a := by
  rw [card_roughAllowed q a hq]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  by_cases hqa : q ≤ a
  · simp [localDensity, hqa, Nat.cast_sub (show 1 ≤ q by omega)]
  · simp [localDensity, hqa, hqR]

theorem roughEvent_probability (Q : Finset ℕ) (a : ℕ)
    (hp : ∀ q ∈ Q, q.Prime) :
    eventProbability Q (roughEvent Q a) = roughDensity Q a := by
  unfold eventProbability roughEvent roughDensity
  rw [Fintype.card_piFinset, card_residueSpace, Nat.cast_prod,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  rw [← Finset.prod_coe_sort Q (fun q => localDensity q a)]
  apply Finset.prod_congr rfl
  intro q _
  exact localDensity_eq_count q.val a (hp q.val q.property).pos

lemma localDensity_nonneg (q a : ℕ) (hq : 1 ≤ q) :
    0 ≤ localDensity q a := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold localDensity
  split
  · exact div_nonneg (by linarith) (by positivity)
  · norm_num

lemma localDensity_le_one (q a : ℕ) (hq : 1 ≤ q) :
    localDensity q a ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold localDensity
  split
  · apply (div_le_one hqR).mpr
    linarith
  · exact le_rfl

lemma localDensity_antitone (q : ℕ) (hq : 1 ≤ q) : Antitone (localDensity q) := by
  intro a b hab
  by_cases hqa : q ≤ a
  · have hqb : q ≤ b := le_trans hqa hab
    simp [localDensity, hqa, hqb]
  · by_cases hqb : q ≤ b
    · have h := localDensity_le_one q b hq
      simpa [localDensity, hqa] using h
    · simp [localDensity, hqa, hqb]

theorem roughDensity_antitone (Q : Finset ℕ)
    (hp : ∀ q ∈ Q, q.Prime) : Antitone (roughDensity Q) := by
  intro a b hab
  unfold roughDensity
  apply Finset.prod_le_prod₀
  · intro q hq
    exact localDensity_nonneg q b (hp q hq).one_le
  · intro q hq
    exact localDensity_antitone q (hp q hq).one_le hab

theorem roughDensity_nonneg (Q : Finset ℕ) (a : ℕ)
    (hp : ∀ q ∈ Q, q.Prime) : 0 ≤ roughDensity Q a := by
  unfold roughDensity
  exact Finset.prod_nonneg (fun q hq => localDensity_nonneg q a (hp q hq).one_le)

lemma roughEvent_inter (Q : Finset ℕ) (a b : ℕ) :
    roughEvent Q a ∩ roughEvent Q b =
      Fintype.piFinset (fun q : Q => roughAllowed q.val a ∩ roughAllowed q.val b) := by
  classical
  ext x
  simp only [roughEvent, Finset.mem_inter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨ha, hb⟩ q
    exact ⟨ha q, hb q⟩
  · intro h
    exact ⟨fun q => (h q).1, fun q => (h q).2⟩

lemma card_erase_pair (q a b : ℕ) (hq : 0 < q) :
    (((Finset.range q).erase (a % q)).erase (b % q)).card =
      if a % q = b % q then q - 1 else q - 2 := by
  have ha : a % q ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt a hq)
  have hb : b % q ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt b hq)
  by_cases h : a % q = b % q
  · simp [h, Finset.card_erase_of_mem hb]
  · rw [if_neg h, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h, hb⟩),
      Finset.card_erase_of_mem ha, Finset.card_range]
    omega

lemma local_joint_factor (q a b : ℕ) (hq : q.Prime) (hab : a ≤ b) :
    ((roughAllowed q a ∩ roughAllowed q b).card : ℝ) / q =
      localDensity q a * localDensity q b *
        (if q ≤ a then
          (if q ∣ b - a then (q : ℝ) / (q - 1) else 1 - 1 / (q - 1 : ℝ)^2)
        else 1) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hsub1 : ((q-1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ q by omega)]
    norm_num
  have hsub2 : ((q-2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub hq2]
    norm_num
  by_cases hqa : q ≤ a
  · have hqb : q ≤ b := le_trans hqa hab
    have hinter : (Finset.range q).erase (a % q) ∩ (Finset.range q).erase (b % q) =
        ((Finset.range q).erase (a % q)).erase (b % q) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      tauto
    rw [roughAllowed, if_pos hqa, roughAllowed, if_pos hqb, hinter,
      card_erase_pair q a b hq.pos]
    have heq : a % q = b % q ↔ q ∣ b - a := Nat.modEq_iff_dvd' hab
    by_cases hdiv : q ∣ b - a
    · have he : a % q = b % q := heq.mpr hdiv
      simp only [if_pos he, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one,
        localDensity, if_pos hqa, if_pos hqb, if_pos hdiv]
      field_simp [hq0, hq1]
      <;> ring
    · have he : a % q ≠ b % q := fun h => hdiv (heq.mp h)
      simp only [if_neg he, hsub2, localDensity, if_pos hqa, if_pos hqb, if_neg hdiv]
      field_simp [hq0, hq1]
      <;> ring
  · by_cases hqb : q ≤ b
    · have hinter : Finset.range q ∩ (Finset.range q).erase (b % q) =
          (Finset.range q).erase (b % q) := by
        exact Finset.inter_eq_right.mpr (Finset.erase_subset _ _)
      simp only [roughAllowed, if_neg hqa, if_pos hqb, hinter,
        Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.mod_lt b hq.pos)),
        Finset.card_range, hsub1, localDensity, one_mul, mul_one]
    · simp [roughAllowed, hqa, hqb, localDensity, hq0]

theorem roughEvent_joint_probability (Q : Finset ℕ) (a b : ℕ)
    (hp : ∀ q ∈ Q, q.Prime) (hab : a ≤ b) :
    eventProbability Q (roughEvent Q a ∩ roughEvent Q b) =
      roughDensity Q a * roughDensity Q b *
        primeCorrelation (Q.filter (fun q => q ≤ a)) (b - a) := by
  unfold eventProbability
  rw [roughEvent_inter, Fintype.card_piFinset, card_residueSpace,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  have hl : (∏ q : Q, ((roughAllowed q.val a ∩ roughAllowed q.val b).card : ℝ) / q.val) =
      ∏ q ∈ Q, localDensity q a * localDensity q b *
        (if q ≤ a then
          (if q ∣ b - a then (q : ℝ) / (q - 1) else 1 - 1 / (q - 1 : ℝ)^2)
        else 1) := by
    rw [← Finset.prod_coe_sort Q]
    apply Finset.prod_congr rfl
    intro q _
    exact local_joint_factor q.val a b (hp q.val q.property) hab
  rw [hl, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  unfold roughDensity primeCorrelation
  rw [Finset.prod_filter]

end Erdos460.CenteredRough
