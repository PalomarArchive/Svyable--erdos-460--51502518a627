import ExactQuestions

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.DeadlineSupport
open Erdos460.Acquisition Erdos460.DeadlineEnvelope Erdos460.ExactQuestions

/-- All remaining possible positive owners of one prime by its deadline.
The upper envelope may contain false positives. -/
def OwnerSupport (n : Nat) (U : Nat → Prop) (p D a : Nat) : Prop :=
  0 < a ∧ a < n ∧ a ≤ D ∧ U a ∧ p ∣ n-a

/-- Equal offsets are compatible: one selected row can acquire several
prime demands. Distinct selected marks must be coprime. -/
def Compatible (n a b : Nat) : Prop :=
  a = b ∨ Nat.Coprime (n-a) (n-b)

theorem fresh_compatible {n a b : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ha : Fresh n tau a) (hb : Fresh n tau b) :
    Compatible n a b := by
  by_cases he : a = b
  · exact Or.inl he
  · exact Or.inr (greedy_pairwise (schedule_to_greedy (ledger_to_schedule h)) ha hb he)

theorem owner_in_support {n p D : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hp : Prime p) (hanchor : ¬ p ∣ n) (hD : D < n) (ht : tau p ≤ D) :
    OwnerSupport n U p D (tau p) ∧ Fresh n tau (tau p) := by
  have htn : tau p < n := by omega
  have hs := ((ledger_to_schedule h).owns p hp (tau p) htn).mp rfl
  have hpos : 0 < tau p := by
    by_cases he : tau p = 0
    · have hd := hs.2
      rw [he,Nat.sub_zero] at hd
      exact False.elim (hanchor hd)
    · omega
  exact ⟨⟨hpos,htn,ht,hU _ hpos hs.1,hs.2⟩,hs.1⟩

theorem cofactor_owner_in_support {n p D : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hc : CleanExcept n U p D) :
    OwnerSupport n U p D (tau p) ∧ Fresh n tau (tau p) := by
  apply owner_in_support h hU hc.2.1 _ hc.1.2.1 (cofactor_deadline h hU hc)
  intro hpn
  exact Nat.not_coprime_of_dvd_of_dvd hc.2.1.1 hc.2.2.1 hpn hc.1.2.2

/-- Disjunctive exclusion. The conflicting prime may be different for
each possible owner. Neither the deadline row nor a particular owner
has to be known selected. -/
theorem owner_support_conflict {n p D b : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hp : Prime p) (hanchor : ¬ p ∣ n) (hD : D < n) (ht : tau p ≤ D)
    (hconf : ∀ a, OwnerSupport n U p D a → ¬ Compatible n a b) :
    ¬ Fresh n tau b := by
  intro hb
  obtain ⟨hs,hf⟩ := owner_in_support h hU hp hanchor hD ht
  exact hconf (tau p) hs (fresh_compatible h hf hb)

theorem cofactor_support_conflict {n p D b : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hc : CleanExcept n U p D)
    (hconf : ∀ a, OwnerSupport n U p D a → ¬ Compatible n a b) :
    ¬ Fresh n tau b := by
  intro hb
  obtain ⟨hs,hf⟩ := cofactor_owner_in_support h hU hc
  exact hconf (tau p) hs (fresh_compatible h hf hb)

/-- If the deadline row remains in the envelope, it cannot exclude an
earlier envelope row. Either that row is itself a possible owner, or
the clean cofactor condition makes it coprime to the deadline row. -/
theorem future_deadline_compatible {n p D b : Nat} {U : Nat → Prop}
    (hc : CleanExcept n U p D) (hD : U D)
    (hb : Candidate n b) (hUb : U b) (hbefore : b ≤ D) :
    ∃ a, OwnerSupport n U p D a ∧ Compatible n a b := by
  by_cases hp : p ∣ n-b
  · exact ⟨b,⟨hb.1,hb.2.1,hbefore,hUb,hp⟩,Or.inl rfl⟩
  · have hlt : b < D := by
      by_cases he : b = D
      · subst b
        exact False.elim (hp hc.2.2.1)
      · omega
    refine ⟨D,⟨hc.1.1,hc.1.2.1,Nat.le_refl D,hD,hc.2.2.1⟩,Or.inr ?_⟩
    apply (coprime_iff_no_common_prime (by have := hc.1.2.1; omega : 0 < n-D)).mpr
    intro q hq hqd hqb
    have hne : q ≠ p := by
      intro he
      subst q
      exact hp hqb
    exact hc.2.2.2 q hq hne hqd b hb.1 hlt hUb hqb

/-- Retain a row only if every independently certified deadline still
has a possible owner compatible with it. This is a finite arithmetic
condition; it does not consult the actual selected set. -/
def SupportPruned (n : Nat) (U : Nat → Prop) (b : Nat) : Prop :=
  Pruned n U b ∧ ∀ p D, CleanExcept n U p D →
    ∃ a, OwnerSupport n U p D a ∧ Compatible n a b

def SupportPrunedThrough (n : Nat) (U : Nat → Prop) (H b : Nat) : Prop :=
  Pruned n U b ∧ ∀ p D, D ≤ H → CleanExcept n U p D →
    ∃ a, OwnerSupport n U p D a ∧ Compatible n a b

/-- In the first round, all future deadlines are redundant. Thus a
finite prefix implementation computes the exact first support envelope
on that prefix, even though the general definition uses all deadlines. -/
theorem initial_support_local {n H b : Nat} (hbH : b ≤ H) :
    SupportPruned n (Candidate n) b ↔
      SupportPrunedThrough n (Candidate n) H b := by
  constructor
  · intro h
    exact ⟨h.1,fun p D _ hc => h.2 p D hc⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro p D hc
    by_cases hDH : D ≤ H
    · exact h.2 p D hDH hc
    · exact future_deadline_compatible hc hc.1 h.1.2.1 h.1.1 (by omega)

theorem support_pruned_sound {n : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U) :
    SoundUpper n tau (SupportPruned n U) := by
  intro b hb hf
  refine ⟨pruned_sound h hU b hb hf,?_⟩
  intro p D hc
  obtain ⟨hs,ha⟩ := cofactor_owner_in_support h hU hc
  exact ⟨tau p,hs,fresh_compatible h ha hf⟩

theorem support_pruned_le_pruned {n b : Nat} {U : Nat → Prop}
    (h : SupportPruned n U b) : Pruned n U b := h.1

theorem support_forced_dominates {n d : Nat} {U : Nat → Prop}
    (h : ForcedFrom n (Pruned n U) d) :
    ForcedFrom n (SupportPruned n U) d :=
  ⟨h.1,fun p hp hpd a ha had hu => h.2 p hp hpd a ha had hu.1⟩

def supportUpper (n : Nat) : Nat → Nat → Prop
  | 0 => Candidate n
  | k+1 => SupportPruned n (supportUpper n k)

theorem support_upper_sound {n : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (k : Nat) : SoundUpper n tau (supportUpper n k) := by
  induction k with
  | zero => exact candidate_sound_upper h
  | succ k ih => exact support_pruned_sound h ih

theorem support_upper_nested (n k d : Nat) :
    supportUpper n (k+1) d → supportUpper n k d := fun h => h.1.1

noncomputable def supportT (n k : Nat) : Rat :=
  filterWeight n (fun d => d*d < n ∧ ForcedFrom n (supportUpper n k) d)

theorem support_T_le (n k : Nat) : supportT n k ≤ S n := by
  classical
  unfold supportT filterWeight S greedyCost greedySupport
  apply harmonic_filter_le
  intro d hd hh
  simp only [decide_eq_true_eq] at hh ⊢
  refine ⟨hh.1,?_⟩
  have hl := schedule_to_ledger (greedy_to_schedule (selected_greedy n))
  exact (greedy_iff_fresh (selected_greedy n) d).mpr
    (forced_from_sound hl (support_upper_sound hl k) hh.2.2)

theorem one_round_support_dominates (n : Nat) : deadlineT n 1 ≤ supportT n 1 := by
  classical
  unfold deadlineT supportT filterWeight
  apply harmonic_filter_le
  intro d hd hh
  simp only [decide_eq_true_eq] at hh ⊢
  exact ⟨hh.1,hh.2.1,support_forced_dominates hh.2.2⟩

/-- A stronger sufficient certificate than the one-round deadline
lower bound. Its uniform divergence is explicitly still open. -/
def SupportDivergence : Prop := Diverges (fun n => supportT n 1)

theorem support_divergence_implies_full (h : SupportDivergence) : Diverges S := by
  intro C
  obtain ⟨N,hN⟩ := h C
  exact ⟨N,fun n hn => Rat.le_trans (hN n hn) (support_T_le n 1)⟩

theorem deadline_divergence_implies_support (h : OneRoundDeadlineDivergence) :
    SupportDivergence := by
  intro C
  obtain ⟨N,hN⟩ := h C
  exact ⟨N,fun n hn => Rat.le_trans (hN n hn) (one_round_support_dominates n)⟩

#print axioms fresh_compatible
#print axioms owner_in_support
#print axioms cofactor_owner_in_support
#print axioms owner_support_conflict
#print axioms cofactor_support_conflict
#print axioms future_deadline_compatible
#print axioms initial_support_local
#print axioms support_pruned_sound
#print axioms support_pruned_le_pruned
#print axioms support_forced_dominates
#print axioms support_upper_sound
#print axioms support_upper_nested
#print axioms support_T_le
#print axioms one_round_support_dominates
#print axioms support_divergence_implies_full
#print axioms deadline_divergence_implies_support

end Erdos460.DeadlineSupport
