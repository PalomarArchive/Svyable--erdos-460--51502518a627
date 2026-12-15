import research.Middle

/-! Finite obstruction to the proposed excess estimate.
No asymptotic sieve or exponential-sum input is assumed or asserted here. -/
namespace Erdos460.Middle
open Finset

/-- Some hit among the first J+1 has a cofactor coprime to the anchor. -/
def EarlyWindow (n J p : ℕ) : Prop :=
  ∃ j ≤ J, (n / p - j).Coprime n

/-- The hit number is exactly the offset quotient. -/
theorem quotient_index {n m p : ℕ} (hm : m ≤ n) (hp : 0 < p) (hd : p ∣ m) :
    n / p = (n-m) / p + m / p := by
  calc
    n / p = (n-m + p * (m / p)) / p := by
      rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel hm]
    _ = _ := Nat.add_mul_div_left _ _ hp

theorem early_of_owner {n m p J : ℕ} {A : Finset ℕ}
    (g : Greedy true n A) (hm : m ∈ A) (hp : 0 < p)
    (hd : p ∣ m) (he : n-m ≤ J*p) : EarlyWindow n J p := by
  have hmn := (mem_Ico.mp (g.1.1 hm)).2
  refine ⟨(n-m)/p, ?_, ?_⟩
  · exact (Nat.div_le_div_right he).trans (by rw [Nat.mul_div_cancel _ hp])
  · rw [quotient_index hmn.le hp hd, Nat.add_sub_cancel_left]
    apply (g.2.1 m hm rfl).of_dvd_left
    exact ⟨p, by rw [Nat.mul_comm, Nat.mul_div_cancel' hd]⟩

/-- Prime mass assigned at a translate. -/
noncomputable def charge (S : Finset ℕ) : ℝ := ∑ p ∈ S, (1:ℝ) / p

/-- If even one prime misses the cofactor window, the owner's
    entire charge is at most twice its excess at threshold T. -/
theorem missed_window {n m p J : ℕ} {A S : Finset ℕ} {T : ℝ}
    (g : Greedy true n A) (hm : m ∈ A) (hp : 0 < p)
    (hd : p ∣ m) (hs : p ∈ S) (hw : ¬ EarlyWindow n J p)
    (ht : 2*T ≤ J) :
    charge S ≤ 2 * max (charge S - T / ((n-m : ℕ) : ℝ)) 0 := by
  have hmn := (mem_Ico.mp (g.1.1 hm)).2
  have ha : (0:ℝ) < ((n-m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hdelay : J*p < n-m := lt_of_not_ge (fun h => hw (early_of_owner g hm hp hd h))
  have hb : 2*T / ((n-m : ℕ) : ℝ) ≤ 1 / (p : ℝ) := by
    apply (div_le_div_iff₀ ha hp').mpr
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right ht hp'.le).trans (by exact_mod_cast hdelay.le)
  have hq : (1:ℝ) / p ≤ charge S :=
    single_le_sum (f := fun q : ℕ => (1:ℝ) / q) (fun _ _ => by positivity) hs
  rw [mul_div_assoc] at hb
  linarith [le_max_left (charge S - T / ((n-m : ℕ) : ℝ)) 0]

noncomputable def earlyCharge (n J : ℕ) (S : Finset ℕ) : ℝ := by
  classical
  exact charge (S.filter (EarlyWindow n J))

/-- Sum the obstruction over the strict middle. The early term
    is charged once per prime by owner_unique when the fibres are prime. -/
theorem delayed_transfer {n Y J : ℕ} {A : Finset ℕ} {T : ℝ}
    (g : Greedy true n A) (R : ℕ → Finset ℕ)
    (hr : ∀ m ∈ band Y n A, ∀ p ∈ R m, p.Prime ∧ p ∣ m)
    (ht : 2*T ≤ J) :
    (∑ m ∈ band Y n A, charge (R m)) ≤
      (∑ m ∈ band Y n A, earlyCharge n J (R m)) +
      2 * ∑ m ∈ band Y n A, max (charge (R m) - T / ((n-m : ℕ) : ℝ)) 0 := by
  classical
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  by_cases h : ∀ p ∈ R m, EarlyWindow n J p
  · have hh : (R m).filter (EarlyWindow n J) = R m := by
      ext p
      simp only [mem_filter]
      exact and_iff_left_of_imp (h p)
    unfold earlyCharge
    rw [hh]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_right _ _))
  push Not at h
  obtain ⟨p,hp,hw⟩ := h
  obtain ⟨hpr,hd⟩ := hr m hm p hp
  apply (missed_window g (mem_filter.mp hm).1 hpr.pos hd hp hw ht).trans
  apply le_add_of_nonneg_left
  unfold earlyCharge charge
  exact sum_nonneg (fun _ _ => by positivity)

/-- A single external set of primes can pay for all early hits.
The prime fibres need no separate disjointness assumption. -/
theorem window_budget {n Y J : ℕ} {A U : Finset ℕ} {T : ℝ}
    (g : Greedy true n A) (R : ℕ → Finset ℕ)
    (hr : ∀ m ∈ band Y n A, ∀ p ∈ R m, p.Prime ∧ p ∣ m)
    (hu : ∀ m ∈ band Y n A, ∀ p ∈ R m, EarlyWindow n J p → p ∈ U)
    (ht : 2*T ≤ J) :
    (∑ m ∈ band Y n A, charge (R m)) ≤ charge U +
      2 * ∑ m ∈ band Y n A, max (charge (R m) - T / ((n-m : ℕ) : ℝ)) 0 := by
  classical
  let F := fun m => (R m).filter (EarlyWindow n J)
  have hd : ((band Y n A : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro m hm b hb hne
    apply disjoint_left.mpr
    intro p hpm hpb
    obtain ⟨hp,hm'⟩ := hr m hm p (mem_filter.mp hpm).1
    have hb' := (hr b hb p (mem_filter.mp hpb).1).2
    exact hne (owner_unique g (mem_filter.mp hm).1 (mem_filter.mp hb).1 hp hm' hb')
  have hsub : (band Y n A).biUnion F ⊆ U := by
    intro p hp
    obtain ⟨m,hm,hpm⟩ := mem_biUnion.mp hp
    exact hu m hm p (mem_filter.mp hpm).1 (mem_filter.mp hpm).2
  apply (delayed_transfer g R hr ht).trans
  refine add_le_add ?_ le_rfl
  change (∑ m ∈ band Y n A, ∑ p ∈ F m, (1:ℝ) / p) ≤ ∑ p ∈ U, (1:ℝ) / p
  rw [← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

end Erdos460.Middle

#print axioms Erdos460.Middle.quotient_index
#print axioms Erdos460.Middle.early_of_owner
#print axioms Erdos460.Middle.missed_window
#print axioms Erdos460.Middle.delayed_transfer
#print axioms Erdos460.Middle.window_budget
