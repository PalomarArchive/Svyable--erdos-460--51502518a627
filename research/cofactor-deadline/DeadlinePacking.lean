import DeadlineSupport
import DeadlineMass

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.DeadlinePacking
open Erdos460.Acquisition Erdos460.DeadlineEnvelope Erdos460.ExactQuestions
open Erdos460.DeadlineSupport Erdos460.DeadlineMass

/-- Arithmetic data only. Validity below does not mention selection. -/
structure PrimeDemand where
  prime : Nat
  deadline : Nat

def PrimeDemand.Certified (n : Nat) (t : PrimeDemand) : Prop :=
  CleanExcept n (Candidate n) t.prime t.deadline ∧
    t.deadline * t.deadline < n

def demandTicket (n : Nat) (t : PrimeDemand) : Ticket :=
  ⟨t.deadline,OwnerSupport n (deadlineUpper n 1) t.prime t.deadline⟩

def baseline (n d : Nat) : Prop :=
  d*d < n ∧ ForcedFrom n (deadlineUpper n 1) d

theorem certified_ticket_valid {n : Nat} {t : PrimeDemand}
    (hc : t.Certified n) : (demandTicket n t).Valid n := by
  let tau := owner n (selected n)
  have hl : Ledger n tau :=
    schedule_to_ledger (greedy_to_schedule (selected_greedy n))
  have ht := cofactor_deadline hl (candidate_sound_upper hl) hc.1
  have hanchor : ¬ t.prime ∣ n := by
    intro hd
    exact Nat.not_coprime_of_dvd_of_dvd hc.1.2.1.1 hc.1.2.2.1 hd hc.1.1.2.2
  obtain ⟨hs,hf⟩ := owner_in_support hl (deadline_upper_sound hl 1)
    hc.1.2.1 hanchor hc.1.1.2.1 ht
  exact ⟨tau t.prime,hs.1,hs.2.1,
    (greedy_iff_fresh (selected_greedy n) _).mpr hf,hs,hs.2.2.1⟩

theorem baseline_selected {n d : Nat} (hd : baseline n d) : selected n d := by
  have hl := schedule_to_ledger (greedy_to_schedule (selected_greedy n))
  exact (greedy_iff_fresh (selected_greedy n) d).mpr
    (deadline_lower_sound hl 1 hd.2)

/-- A prescribed shallow packing: every deadline is certified from
Candidate, its support is filtered by one deadline round, and its
deadline lies in the strict square-root prefix. -/
def ValidPacking (n : Nat) (ts : List PrimeDemand) : Prop :=
  (∀ t ∈ ts, t.Certified n) ∧
  (ts.map (demandTicket n)).Pairwise Ticket.Disjoint ∧
  (∀ t ∈ ts, ∀ d, baseline n d → ¬ (demandTicket n t).support d)

def packingCredit (ts : List PrimeDemand) : Rat :=
  harmonic (ts.map PrimeDemand.deadline)

/-- Arithmetic deadlines give extra rational mass at the very same
endpoint as the old forced lower bound. -/
theorem packing_lower_bound {n : Nat} {ts : List PrimeDemand}
    (h : ValidPacking n ts) : deadlineT n 1 + packingCredit ts ≤ S n := by
  have hb := disjoint_family_bonus (baseline n) (ts.map (demandTicket n))
    (fun d _ _ hd => baseline_selected hd)
    (by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact certified_ticket_valid (h.1 u hu)) h.2.1
    (by
      intro t ht d hd
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact h.2.2 u hu d hd)
  change filterWeight n (baseline n) +
    harmonic ((ts.map (demandTicket n)).map Ticket.deadline) ≤ S n at hb
  rw [List.map_map] at hb
  change deadlineT n 1 + packingCredit ts ≤ S n at hb
  exact hb

theorem empty_packing (n : Nat) : ValidPacking n [] := by
  constructor
  · intro t ht
    simp at ht
  · constructor
    · exact List.Pairwise.nil
    · intro t ht
      simp at ht

/-- This is the open uniform arithmetic supply statement, not a
theorem. Depth and prefix are fixed; no selected-set oracle is used. -/
def ShallowPackingDivergence : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n →
    ∃ ts, ValidPacking n ts ∧ (C : Rat) ≤ deadlineT n 1 + packingCredit ts

theorem packing_divergence_implies_full (h : ShallowPackingDivergence) :
    Diverges S := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨ts,hv,hc⟩ := hN n hn
  exact Rat.le_trans hc (packing_lower_bound hv)

theorem deadline_divergence_implies_packing (h : OneRoundDeadlineDivergence) :
    ShallowPackingDivergence := by
  intro C
  obtain ⟨N,hN⟩ := h C
  refine ⟨N,?_⟩
  intro n hn
  refine ⟨[],empty_packing n,?_⟩
  simpa [packingCredit,harmonic,Rat.add_zero] using hN n hn

theorem packing_bounded_same_endpoint {n : Nat} {C : Rat}
    (hC : S n ≤ C) {ts : List PrimeDemand} (hv : ValidPacking n ts) :
    deadlineT n 1 + packingCredit ts ≤ C :=
  Rat.le_trans (packing_lower_bound hv) hC

#print axioms certified_ticket_valid
#print axioms baseline_selected
#print axioms packing_lower_bound
#print axioms empty_packing
#print axioms packing_divergence_implies_full
#print axioms deadline_divergence_implies_packing
#print axioms packing_bounded_same_endpoint

end Erdos460.DeadlinePacking
