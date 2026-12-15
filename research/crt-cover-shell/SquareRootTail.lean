import AcquisitionFixedPoint
import Init.Data.List.Perm
import Init.Data.List.Nat.Range

set_option warningAsError true

namespace Erdos460.Acquisition.SquareRootTail

/-- The exact finite prime budget below the cutoff. -/
noncomputable def smallPrimes (A : Nat) : List Nat := by
  classical
  exact (List.range A).filter (fun p => decide (Prime p))

theorem mem_smallPrimes {A p : Nat} :
    p ∈ smallPrimes A ↔ p < A ∧ Prime p := by
  classical
  simp only [smallPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq]

/-- A positive integer strictly below a square is a unit, a prime, or
has a prime factor strictly below the square-root cutoff. -/
theorem prime_or_small_factor {A m : Nat} (hm : 0 < m) (hsize : m < A*A) :
    m = 1 ∨ Prime m ∨ ∃ p, Prime p ∧ p < A ∧ p ∣ m := by
  classical
  by_cases h1 : m = 1
  · exact Or.inl h1
  by_cases hprime : Prime m
  · exact Or.inr (Or.inl hprime)
  by_cases hsmall : ∃ p, Prime p ∧ p < A ∧ p ∣ m
  · exact Or.inr (Or.inr hsmall)
  exfalso
  obtain ⟨p,hp,hpm⟩ := prime_factor (by omega : 1 < m)
  have hAp : A ≤ p := by
    by_cases hlt : p < A
    · exact False.elim (hsmall ⟨p,hp,hlt,hpm⟩)
    · omega
  obtain ⟨k,hk⟩ := hpm
  have hkpos : 0 < k := by
    by_cases hk0 : k = 0
    · rw [hk0, Nat.mul_zero] at hk
      omega
    · omega
  have hk1 : k ≠ 1 := by
    intro he
    apply hprime
    rw [hk, he, Nat.mul_one]
    exact hp
  obtain ⟨q,hq,hqk⟩ := prime_factor (by omega : 1 < k)
  have hqm : q ∣ m := by
    rw [hk]
    exact Nat.dvd_mul_left_of_dvd hqk p
  have hAq : A ≤ q := by
    by_cases hlt : q < A
    · exact False.elim (hsmall ⟨q,hq,hlt,hqm⟩)
    · omega
  have hqle := Nat.le_of_dvd hkpos hqk
  have hprod := Nat.mul_le_mul hAp (show A ≤ k by omega)
  rw [← hk] at hprod
  omega

theorem composite_small_factor {A m : Nat} (hm : 0 < m) (hsize : m < A*A)
    (hunit : m ≠ 1) (hprime : ¬ Prime m) :
    ∃ p, Prime p ∧ p < A ∧ p ∣ m := by
  rcases prime_or_small_factor hm hsize with h | h | h
  · exact False.elim (hunit h)
  · exact False.elim (hprime h)
  · exact h

/-- A canonical choice is used only after existence is proved. -/
noncomputable def smallFactor (A m : Nat) : Nat := by
  classical
  exact if h : ∃ p, Prime p ∧ p < A ∧ p ∣ m then Classical.choose h else 0

theorem smallFactor_spec {A m : Nat}
    (h : ∃ p, Prime p ∧ p < A ∧ p ∣ m) :
    Prime (smallFactor A m) ∧ smallFactor A m < A ∧ smallFactor A m ∣ m := by
  classical
  unfold smallFactor
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Any pairwise-coprime family injects its small-factor rows into the
actual primes below A. This does not need maximality or greediness. -/
theorem coprime_small_factor_count {n A : Nat} (xs : List Nat) (hnd : xs.Nodup)
    (hpair : ∀ a, a ∈ xs → ∀ b, b ∈ xs → a ≠ b → Nat.Coprime (n-a) (n-b))
    (hfactor : ∀ a, a ∈ xs → ∃ p, Prime p ∧ p < A ∧ p ∣ n-a) :
    xs.length ≤ (smallPrimes A).length := by
  classical
  let f : Nat → Nat := fun a => smallFactor A (n-a)
  have hf : ∀ a, a ∈ xs → Prime (f a) ∧ f a < A ∧ f a ∣ n-a := by
    intro a ha
    exact smallFactor_spec (hfactor a ha)
  have hmap : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := hnd)
    intro a b ha hb hab he
    have hfa := hf a ha
    have hfb := hf b hb
    apply Nat.not_coprime_of_dvd_of_dvd hfa.1.1 hfa.2.2 ?_
      (hpair a ha b hb hab)
    rw [he]
    exact hfb.2.2
  have hsub : xs.map f ⊆ smallPrimes A := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact mem_smallPrimes.mpr ⟨(hf a ha).2.1,(hf a ha).1⟩
  have hlen := List.Nodup.length_le_of_subset hmap hsub
  simpa only [List.length_map] using hlen

theorem selected_small_factor_count {n A : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (xs : List Nat) (hnd : xs.Nodup)
    (hrows : ∀ a, a ∈ xs → S a ∧ ∃ p, Prime p ∧ p < A ∧ p ∣ n-a) :
    xs.length ≤ (smallPrimes A).length := by
  apply coprime_small_factor_count xs hnd
  · intro a ha b hb hne
    exact greedy_pairwise hG (hrows a ha).1 (hrows b hb).1 hne
  · exact fun a ha => (hrows a ha).2

/-- Taking A = D+1 gives the strict square-shell tail split. -/
theorem square_tail_split {n A a : Nat} (hN : n ≤ A*A) (ha : 0 < a) (han : a < n) :
    n-a = 1 ∨ Prime (n-a) ∨ ∃ p, Prime p ∧ p < A ∧ p ∣ n-a := by
  apply prime_or_small_factor
  · omega
  · omega

/-- All selected composite rows at positive offsets fit the prime budget;
in particular this holds for the tail a ≥ A when n ≤ A². -/
theorem selected_composite_tail_count {n A : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hN : n ≤ A*A) (xs : List Nat) (hnd : xs.Nodup)
    (hrows : ∀ a, a ∈ xs → S a ∧ 0 < a ∧ n-a ≠ 1 ∧ ¬ Prime (n-a)) :
    xs.length ≤ (smallPrimes A).length := by
  apply selected_small_factor_count hG xs hnd
  intro a ha
  obtain ⟨hs,hpos,hunit,hprime⟩ := hrows a ha
  refine ⟨hs,?_⟩
  have han := ((hG a).mp hs).1
  exact composite_small_factor (by omega) (by omega) hunit hprime

/-- The strict square boundary is indispensable: 4 is composite but has
no prime factor strictly below 2. -/
theorem strict_square_boundary :
    ¬ ((4 : Nat) = 1 ∨ Prime 4 ∨ ∃ p, Prime p ∧ p < 2 ∧ p ∣ 4) := by
  intro h
  rcases h with h | h | ⟨p,hp,hlt,_⟩
  · omega
  · have hh := h.2 2 (by decide)
    omega
  · have hp1 := hp.1
    omega

/-- Positive control immediately above the sharp cutoff. -/
theorem composite_positive_control :
    ∃ p, Prime p ∧ p < 3 ∧ p ∣ 4 := by
  apply composite_small_factor (by decide : 0 < 4) (by decide : 4 < 3*3)
    (by decide : (4 : Nat) ≠ 1)
  intro hp
  exact strict_square_boundary (Or.inr (Or.inl hp))

#print axioms mem_smallPrimes
#print axioms prime_or_small_factor
#print axioms composite_small_factor
#print axioms smallFactor_spec
#print axioms coprime_small_factor_count
#print axioms selected_small_factor_count
#print axioms square_tail_split
#print axioms selected_composite_tail_count
#print axioms strict_square_boundary
#print axioms composite_positive_control

end Erdos460.Acquisition.SquareRootTail
