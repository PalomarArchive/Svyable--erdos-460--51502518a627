import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.DeadlineEnvelope
open Erdos460.Acquisition

/-- Strict positive offsets which pass the selected anchor. -/
def Candidate (n d : Nat) : Prop :=
  0 < d ∧ d < n ∧ Nat.Coprime (n-d) n

/-- U is a sound relaxation of the positive selected set. It can
contain false positives; its construction need not know the greedy scan. -/
def SoundUpper (n : Nat) (tau : Nat → Nat) (U : Nat → Prop) : Prop :=
  ∀ d, 0 < d → Fresh n tau d → U d

theorem fresh_candidate {n d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : 0 < d) (hf : Fresh n tau d) : Candidate n d := by
  have hg := schedule_to_greedy (ledger_to_schedule h)
  have hz := greedy_zero hg (by have := hf.1; omega)
  exact ⟨hd,hf.1,by simpa using ((hg d).mp hf).2 0 hd hz⟩

theorem candidate_sound_upper {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) :
    SoundUpper n tau (Candidate n) := fun _ hd hf => fresh_candidate h hd hf

/-- All other factors of the row have no potential earlier owner.
The distinguished prime p is allowed to have earlier occurrences.
Crucially the row itself need not be selected or even belong to U. -/
def CleanExcept (n : Nat) (U : Nat → Prop) (p d : Nat) : Prop :=
  Candidate n d ∧ Prime p ∧ p ∣ n-d ∧
    ∀ q, Prime q → q ≠ p → q ∣ n-d →
      ∀ a, 0 < a → a < d → U a → ¬ q ∣ n-a

/-- Chronological cofactor deadline. Coverage alone permits any
prime in the row to be claimed by the deadline; synchrony and the
absence of all other earlier owners force this particular prime. -/
theorem cofactor_deadline {n p d : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hc : CleanExcept n U p d) : tau p ≤ d := by
  obtain ⟨hd,hp,hpd,hclean⟩ := hc
  apply Classical.byContradiction
  intro hbad
  obtain ⟨q,hq,hne,hqd,hqt⟩ := delayed_predecessor h hd.2.1 hp hpd (by omega)
  have hqmark := h.incidence q hq (by have := hd.2.1; omega)
  have hqpos : 0 < tau q := by
    by_cases hz : tau q = 0
    · rw [hz,Nat.sub_zero] at hqmark
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hqd hqmark hd.2.2)
    · omega
  have hf := ((ledger_to_schedule h).owns q hq _ (by have := hd.2.1; omega)).mp rfl
  exact hclean q hq hne hqd (tau q) hqpos hqt (hU _ hqpos hf.1) hqmark

/-- When the clean row itself is ruled out as an owner, the deadline
is strict. This allows sound feedback from any stronger upper bound. -/
theorem cofactor_strict_deadline {n p d : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hc : CleanExcept n U p d) (hout : ¬ U d) : tau p < d := by
  have hle := cofactor_deadline h hU hc
  by_cases he : tau p = d
  · have hf := ((ledger_to_schedule h).owns p hc.2.1 d hc.1.2.1).mp he
    exact False.elim (hout (hU d hc.1.1 hf.1))
  · omega

/-- Strongest local version: the clean-except row is selected exactly
when its distinguished prime has not yet been acquired. There is no
claim that the deadline row itself is always selected. -/
theorem cofactor_selection_iff {n p d : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hc : CleanExcept n U p d) : Fresh n tau d ↔ d ≤ tau p := by
  constructor
  · intro hf
    exact hf.2 p hc.2.1 hc.2.2.1
  · intro hge
    have hle := cofactor_deadline h hU hc
    have he : tau p = d := by omega
    exact ((ledger_to_schedule h).owns p hc.2.1 d hc.1.2.1).mp he |>.1

theorem cofactor_rejection_iff {n p d : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hc : CleanExcept n U p d) : ¬ Fresh n tau d ↔ tau p < d := by
  rw [cofactor_selection_iff h hU hc]
  omega

/-- Every claimed prime rules out all subsequent occurrences as owners,
even when the certificate only proves a deadline, not an owner time. -/
def Pruned (n : Nat) (U : Nat → Prop) (d : Nat) : Prop :=
  U d ∧ Candidate n d ∧
    ∀ p, Prime p → p ∣ n-d → ∀ e, e < d → ¬ CleanExcept n U p e

theorem pruned_sound {n : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U) :
    SoundUpper n tau (Pruned n U) := by
  intro d hd hf
  refine ⟨hU d hd hf,fresh_candidate h hd hf,?_⟩
  intro p hp hpd e he hc
  have hle := cofactor_deadline h hU hc
  have hge := hf.2 p hp hpd
  omega

/-- A certified positive row if no earlier possible owner conflicts. -/
def ForcedFrom (n : Nat) (U : Nat → Prop) (d : Nat) : Prop :=
  Candidate n d ∧
    ∀ p, Prime p → p ∣ n-d →
      ∀ a, 0 < a → a < d → U a → ¬ p ∣ n-a

theorem forced_from_sound {n d : Nat} {tau : Nat → Nat} {U : Nat → Prop}
    (h : Ledger n tau) (hU : SoundUpper n tau U)
    (hf : ForcedFrom n U d) : Fresh n tau d := by
  obtain ⟨hd,hclean⟩ := hf
  refine ⟨hd.2.1,?_⟩
  intro p hp hpd
  apply Classical.byContradiction
  intro hbad
  have hlt : tau p < d := by omega
  have hmark := h.incidence p hp (by have := hd.2.1; omega)
  have hpos : 0 < tau p := by
    by_cases hz : tau p = 0
    · rw [hz,Nat.sub_zero] at hmark
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hmark hd.2.2)
    · omega
  have hfr := ((ledger_to_schedule h).owns p hp _ (by have := hd.2.1; omega)).mp rfl
  exact hclean p hp hpd (tau p) hpos hlt (hU _ hpos hfr.1) hmark

theorem forced_clean_except {n p d : Nat} {U : Nat → Prop}
    (hf : ForcedFrom n U d) (hp : Prime p) (hpd : p ∣ n-d) :
    CleanExcept n U p d :=
  ⟨hf.1,hp,hpd,fun q hq _ hqd a ha hlt hu => hf.2 q hq hqd a ha hlt hu⟩

/-- Ordinary first lower / upper peeling, written in prime-incidence
form. The new deadline relaxation is contained in this upper bound. -/
def OrdinaryUpper (n : Nat) (U : Nat → Prop) (d : Nat) : Prop :=
  Candidate n d ∧ ∀ p, Prime p → p ∣ n-d →
    ∀ a, a < d → ForcedFrom n U a → ¬ p ∣ n-a

theorem pruned_le_ordinary {n d : Nat} {U : Nat → Prop}
    (hd : Pruned n U d) : OrdinaryUpper n U d := by
  refine ⟨hd.2.1,?_⟩
  intro p hp hpd a had hf hpa
  exact hd.2.2 p hp hpd a had (forced_clean_except hf hp hpa)

theorem deadline_lower_dominates {n d : Nat} {U : Nat → Prop}
    (hd : ForcedFrom n (OrdinaryUpper n U) d) :
    ForcedFrom n (Pruned n U) d :=
  ⟨hd.1,fun p hp hpd a ha had hu =>
    hd.2 p hp hpd a ha had (pruned_le_ordinary hu)⟩

/-- Iterate sound upper relaxations without importing any draft. -/
def deadlineUpper (n : Nat) : Nat → Nat → Prop
  | 0 => Candidate n
  | k+1 => Pruned n (deadlineUpper n k)

theorem deadline_upper_sound {n : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (k : Nat) : SoundUpper n tau (deadlineUpper n k) := by
  induction k with
  | zero => exact candidate_sound_upper h
  | succ k ih => exact pruned_sound h ih

theorem deadline_upper_nested (n k d : Nat) :
    deadlineUpper n (k+1) d → deadlineUpper n k d := fun hd => hd.1

theorem deadline_lower_sound {n d : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (k : Nat) (hd : ForcedFrom n (deadlineUpper n k) d) : Fresh n tau d :=
  forced_from_sound h (deadline_upper_sound h k) hd

#print axioms fresh_candidate
#print axioms candidate_sound_upper
#print axioms cofactor_deadline
#print axioms cofactor_strict_deadline
#print axioms cofactor_selection_iff
#print axioms cofactor_rejection_iff
#print axioms pruned_sound
#print axioms forced_from_sound
#print axioms forced_clean_except
#print axioms pruned_le_ordinary
#print axioms deadline_lower_dominates
#print axioms deadline_upper_sound
#print axioms deadline_upper_nested
#print axioms deadline_lower_sound

end Erdos460.DeadlineEnvelope
