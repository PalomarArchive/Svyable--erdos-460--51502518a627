import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sum
import Lean.Elab.Tactic.Omega

set_option warningAsError true

namespace Erdos460.WeightedHall

open Finset

universe u v

abbrev Tickets {I : Type u} (d : I → ℕ) := (i : I) × Fin (d i)

/-- All units belonging to the rows or owners in U. -/
def ticketsOn {I : Type u} (d : I → ℕ) (U : Finset I) : Finset (Tickets d) :=
  U.sigma fun i => Finset.univ

@[simp] theorem mem_ticketsOn {I : Type u} (d : I → ℕ) (U : Finset I)
    (t : Tickets d) : t ∈ ticketsOn d U ↔ t.1 ∈ U := by
  simp [ticketsOn]

@[simp] theorem card_ticketsOn {I : Type u} (d : I → ℕ) (U : Finset I) :
    (ticketsOn d U).card = ∑ i ∈ U, d i := by
  simp [ticketsOn, Finset.card_sigma]

/-- Every legal owner of every row in U is retained. -/
def neighbors {I : Type u} {O : Type v} [DecidableEq O]
    (N : I → Finset O) (U : Finset I) : Finset O := U.biUnion N

/-- Rows may split into units among legal owners. Owner capacities are global. -/
def TicketAllocation {I : Type u} {O : Type v}
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) : Prop :=
  ∃ f : Tickets d → Tickets c, Function.Injective f ∧
    ∀ t, (f t).1 ∈ N t.1

def CutCondition {I : Type u} {O : Type v} [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) : Prop :=
  ∀ U : Finset I, (∑ i ∈ U, d i) ≤ ∑ o ∈ neighbors N U, c o

private theorem ticket_union {I : Type u} {O : Type v}
    [DecidableEq I] [DecidableEq O] (N : I → Finset O)
    (d : I → ℕ) (c : O → ℕ) (S : Finset (Tickets d)) :
    S.biUnion (fun t => ticketsOn c (N t.1)) =
      ticketsOn c (neighbors N (S.image Sigma.fst)) := by
  ext y
  simp only [Finset.mem_biUnion, mem_ticketsOn, neighbors, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, hy⟩
    exact ⟨t.1, ⟨t, ht, rfl⟩, hy⟩
  · rintro ⟨i, ⟨t, ht, hti⟩, hy⟩
    exact ⟨t, ht, hti.symm ▸ hy⟩

/-- Weighted Hall: complete-neighborhood cuts are both necessary and sufficient. -/
theorem cutCondition_iff_ticketAllocation {I : Type u} {O : Type v}
    [Finite I] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) :
    CutCondition N d c ↔ TicketAllocation N d c := by
  classical
  constructor
  · intro hcut
    have hhall : ∀ S : Finset (Tickets d),
        S.card ≤ (S.biUnion fun t => ticketsOn c (N t.1)).card := by
      intro S
      have hsub : S ⊆ ticketsOn d (S.image Sigma.fst) := by
        intro t ht
        exact (mem_ticketsOn _ _ _).mpr (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
      calc
        S.card ≤ (ticketsOn d (S.image Sigma.fst)).card := Finset.card_le_card hsub
        _ = ∑ i ∈ S.image Sigma.fst, d i := card_ticketsOn _ _
        _ ≤ ∑ o ∈ neighbors N (S.image Sigma.fst), c o := hcut _
        _ = (S.biUnion fun t => ticketsOn c (N t.1)).card := by
          rw [ticket_union, card_ticketsOn]
    obtain ⟨f, hfi, hfn⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective'
        (fun t : Tickets d => ticketsOn c (N t.1))).mp hhall
    exact ⟨f, hfi, fun t => (mem_ticketsOn _ _ _).mp (hfn t)⟩
  · rintro ⟨f, hfi, hfn⟩ U
    have hsub : (ticketsOn d U).image f ⊆ ticketsOn c (neighbors N U) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      apply (mem_ticketsOn _ _ _).mpr
      exact Finset.mem_biUnion.mpr ⟨t.1, (mem_ticketsOn _ _ _).mp ht, hfn t⟩
    calc
      (∑ i ∈ U, d i) = (ticketsOn d U).card := (card_ticketsOn _ _).symm
      _ = ((ticketsOn d U).image f).card :=
        (Finset.card_image_of_injective _ hfi).symm
      _ ≤ (ticketsOn c (neighbors N U)).card := Finset.card_le_card hsub
      _ = ∑ o ∈ neighbors N U, c o := card_ticketsOn _ _

/-- All real capacity slots, plus one shared reservoir of E extra slots. -/
def augmentedTargets {I : Type u} {O : Type v}
    (N : I → Finset O) (c : O → ℕ) (E : ℕ) (i : I) :
    Finset (Tickets c ⊕ Fin E) :=
  (ticketsOn c (N i)).disjSum Finset.univ

/-- At most E units remain unpaid by real owner capacity. This definition
    alone does not require a real owner for a reservoir unit. -/
def ReservoirAllocation {I : Type u} {O : Type v}
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) : Prop :=
  ∃ f : Tickets d → (Tickets c ⊕ Fin E), Function.Injective f ∧
    ∀ t, f t ∈ augmentedTargets N c E t.1

/-- Every cut has the same single global shortfall allowance E. -/
def DeficitCondition {I : Type u} {O : Type v} [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) : Prop :=
  ∀ U : Finset I, (∑ i ∈ U, d i) ≤ (∑ o ∈ neighbors N U, c o) + E

private theorem augmented_union {I : Type u} {O : Type v}
    [DecidableEq I] [DecidableEq O] (N : I → Finset O)
    (d : I → ℕ) (c : O → ℕ) (E : ℕ) (S : Finset (Tickets d))
    (hS : S.Nonempty) :
    S.biUnion (fun t => augmentedTargets N c E t.1) =
      (ticketsOn c (neighbors N (S.image Sigma.fst))).disjSum Finset.univ := by
  ext z
  rcases z with y | k
  · simp only [Finset.mem_biUnion, augmentedTargets, Finset.inl_mem_disjSum,
      mem_ticketsOn, neighbors, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, hy⟩
      exact ⟨t.1, ⟨t, ht, rfl⟩, hy⟩
    · rintro ⟨i, ⟨t, ht, hti⟩, hy⟩
      exact ⟨t, ht, hti.symm ▸ hy⟩
  · simp [augmentedTargets, hS]

/-- Exact finite cut sufficiency for a shared reservoir. -/
theorem deficitCondition_iff_reservoirAllocation {I : Type u} {O : Type v}
    [Finite I] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) :
    DeficitCondition N d c E ↔ ReservoirAllocation N d c E := by
  classical
  constructor
  · intro hcut
    have hhall : ∀ S : Finset (Tickets d),
        S.card ≤ (S.biUnion fun t => augmentedTargets N c E t.1).card := by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simp
      have hsub : S ⊆ ticketsOn d (S.image Sigma.fst) := by
        intro t ht
        exact (mem_ticketsOn _ _ _).mpr (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
      calc
        S.card ≤ (ticketsOn d (S.image Sigma.fst)).card := Finset.card_le_card hsub
        _ = ∑ i ∈ S.image Sigma.fst, d i := card_ticketsOn _ _
        _ ≤ (∑ o ∈ neighbors N (S.image Sigma.fst), c o) + E := hcut _
        _ = (S.biUnion fun t => augmentedTargets N c E t.1).card := by
          rw [augmented_union _ _ _ _ _ hS]
          simp
    exact (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun t : Tickets d => augmentedTargets N c E t.1)).mp hhall
  · rintro ⟨f, hfi, hfn⟩ U
    have hsub : (ticketsOn d U).image f ⊆
        (ticketsOn c (neighbors N U)).disjSum (Finset.univ : Finset (Fin E)) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      have htU := (mem_ticketsOn _ _ _).mp ht
      have hlegal := hfn t
      cases he : f t with
      | inl y =>
          rw [he] at hlegal
          apply Finset.inl_mem_disjSum.mpr
          apply (mem_ticketsOn _ _ _).mpr
          apply Finset.mem_biUnion.mpr
          exact ⟨t.1, htU, (mem_ticketsOn _ _ _).mp
            (Finset.inl_mem_disjSum.mp hlegal)⟩
      | inr k => simp
    calc
      (∑ i ∈ U, d i) = (ticketsOn d U).card := (card_ticketsOn _ _).symm
      _ = ((ticketsOn d U).image f).card :=
        (Finset.card_image_of_injective _ hfi).symm
      _ ≤ ((ticketsOn c (neighbors N U)).disjSum
          (Finset.univ : Finset (Fin E))).card := Finset.card_le_card hsub
      _ = (∑ o ∈ neighbors N U, c o) + E := by simp

/-- Maximum positive cut deficit. The empty cut contributes zero. -/
def maximumDeficit {I : Type u} {O : Type v}
    [Fintype I] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) : ℕ :=
  Finset.univ.powerset.sup fun U => (∑ i ∈ U, d i) - ∑ o ∈ neighbors N U, c o

theorem deficitCondition_iff_maximumDeficit_le {I : Type u} {O : Type v}
    [Fintype I] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) :
    DeficitCondition N d c E ↔ maximumDeficit N d c ≤ E := by
  simp only [DeficitCondition, maximumDeficit, Finset.sup_le_iff,
    Finset.mem_powerset, Finset.subset_univ, forall_true_left]
  constructor <;> intro h U <;> have := h U <;> omega

/-- The least possible reservoir size is exactly the maximum cut deficit. -/
theorem reservoirAllocation_iff_maximumDeficit_le {I : Type u} {O : Type v}
    [Fintype I] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) :
    ReservoirAllocation N d c E ↔ maximumDeficit N d c ≤ E := by
  rw [← deficitCondition_iff_reservoirAllocation,
    deficitCondition_iff_maximumDeficit_le]

theorem optimal_reservoir_exists {I : Type u} {O : Type v}
    [Fintype I] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) :
    ReservoirAllocation N d c (maximumDeficit N d c) := by
  exact (reservoirAllocation_iff_maximumDeficit_le N d c _).mpr le_rfl

#print axioms cutCondition_iff_ticketAllocation
#print axioms deficitCondition_iff_reservoirAllocation
#print axioms deficitCondition_iff_maximumDeficit_le
#print axioms reservoirAllocation_iff_maximumDeficit_le
#print axioms optimal_reservoir_exists

end Erdos460.WeightedHall
