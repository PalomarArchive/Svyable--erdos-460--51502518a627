import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

set_option warningAsError true

namespace Erdos460.WeightedHall

open Finset

universe u v

abbrev Tickets {I : Type u} (d : I → ℕ) := (i : I) × Fin (d i)

/-- All units belonging to the rows or owners in U. -/
def ticketsOn {I : Type u} (d : I → ℕ) (U : Finset I) : Finset (Tickets d) :=
  U.sigma fun _ => Finset.univ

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
  let : Fintype I := Fintype.ofFinite I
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
  · simp only [Finset.mem_biUnion, augmentedTargets, Finset.inr_mem_disjSum,
      Finset.mem_univ, and_true, iff_true]
    exact hS

/-- Exact finite cut sufficiency for a shared reservoir. -/
theorem deficitCondition_iff_reservoirAllocation {I : Type u} {O : Type v}
    [Finite I] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) :
    DeficitCondition N d c E ↔ ReservoirAllocation N d c E := by
  classical
  let : Fintype I := Fintype.ofFinite I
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

/-- The total number of units routed to an owner. -/
def ownerLoad {T : Type u} {O : Type v} [Fintype T] [DecidableEq O]
    (g : T → O) (o : O) : ℕ :=
  (Finset.univ.filter fun t => g t = o).card

/-- Every demand unit is routed to a legal owner. Only the positive excess
    over each owner's single global capacity is charged. -/
def FullAllocation {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) : Prop :=
  ∃ g : Tickets d → O, (∀ t, g t ∈ N t.1) ∧
    (∑ o, (ownerLoad g o - c o)) ≤ E

/-- If all but a set of bad units fit the capacities, total positive owner
    excess is at most the number of bad units. -/
theorem overflow_le_bad {T : Type u} {O : Type v}
    [Fintype T] [Fintype O] [DecidableEq T] [DecidableEq O]
    (g : T → O) (c : O → ℕ) (bad : Finset T)
    (hgood : ∀ o, (Finset.univ.filter fun t => t ∉ bad ∧ g t = o).card ≤ c o) :
    (∑ o, (ownerLoad g o - c o)) ≤ bad.card := by
  classical
  have hpoint (o : O) :
      ownerLoad g o - c o ≤ (bad.filter fun t => g t = o).card := by
    have hsub : (Finset.univ.filter fun t => g t = o) ⊆
        (Finset.univ.filter fun t => t ∉ bad ∧ g t = o) ∪
          (bad.filter fun t => g t = o) := by
      intro t ht
      have hto := (Finset.mem_filter.mp ht).2
      by_cases hb : t ∈ bad
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hb, hto⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hb, hto⟩))
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hg := hgood o
    unfold ownerLoad
    omega
  calc
    (∑ o, (ownerLoad g o - c o)) ≤ ∑ o, (bad.filter fun t => g t = o).card :=
      Finset.sum_le_sum fun o _ => hpoint o
    _ = bad.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter bad (Finset.univ : Finset O) g

/-- Reroute reservoir units to real legal owners. Nonempty neighborhoods
    are required only for rows with positive demand. -/
theorem fullAllocation_of_reservoirAllocation {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ)
    (hN : ∀ i, 0 < d i → (N i).Nonempty)
    (hres : ReservoirAllocation N d c E) :
    FullAllocation N d c E := by
  classical
  obtain ⟨f, hfi, hfn⟩ := hres
  have hex (t : Tickets d) : (N t.1).Nonempty :=
    hN t.1 (lt_of_le_of_lt (Nat.zero_le _) t.2.isLt)
  let fallback (t : Tickets d) : O := Classical.choose (hex t)
  have hfallback (t : Tickets d) : fallback t ∈ N t.1 := Classical.choose_spec (hex t)
  let g (t : Tickets d) : O := Sum.elim Sigma.fst (fun _ => fallback t) (f t)
  let bad : Finset (Tickets d) := Finset.univ.filter fun t => ∃ k, f t = Sum.inr k
  have hlegal (t : Tickets d) : g t ∈ N t.1 := by
    have h := hfn t
    cases he : f t with
    | inl s =>
        rw [he] at h
        have hs := (mem_ticketsOn _ _ _).mp (Finset.inl_mem_disjSum.mp h)
        simpa [g, he] using hs
    | inr k => simpa [g, he] using hfallback t
  let fb (t : bad) : Fin E :=
    Classical.choose ((Finset.mem_filter.mp t.property).2)
  have hfb (t : bad) : f t = Sum.inr (fb t) :=
    Classical.choose_spec ((Finset.mem_filter.mp t.property).2)
  have hfbi : Function.Injective fb := by
    intro s t h
    apply Subtype.ext
    apply hfi
    rw [hfb s, hfb t, h]
  have hbad : bad.card ≤ E := by
    simpa using Fintype.card_le_of_injective fb hfbi
  have hgood (o : O) :
      (Finset.univ.filter fun t => t ∉ bad ∧ g t = o).card ≤ c o := by
    let G : Finset (Tickets d) := Finset.univ.filter fun t => t ∉ bad ∧ g t = o
    have hsub : G.image f ⊆
        (ticketsOn c {o}).disjSum (∅ : Finset (Fin E)) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      have ht' := (Finset.mem_filter.mp ht).2
      cases he : f t with
      | inl s =>
          apply Finset.inl_mem_disjSum.mpr
          apply (mem_ticketsOn _ _ _).mpr
          apply Finset.mem_singleton.mpr
          simpa [g, he] using ht'.2
      | inr k =>
          exact False.elim (ht'.1 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, k, he⟩))
    calc
      G.card = (G.image f).card := (Finset.card_image_of_injective _ hfi).symm
      _ ≤ ((ticketsOn c {o}).disjSum (∅ : Finset (Fin E))).card :=
        Finset.card_le_card hsub
      _ = c o := by simp
  exact ⟨g, hlegal, (overflow_le_bad g c bad hgood).trans hbad⟩

/-- Every complete legal allocation pays every cut deficit. -/
theorem deficitCondition_of_fullAllocation {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ)
    (hfull : FullAllocation N d c E) :
    DeficitCondition N d c E := by
  classical
  obtain ⟨g, hlegal, hE⟩ := hfull
  intro U
  have hmaps : (↑(ticketsOn d U) : Set (Tickets d)).MapsTo g
      (↑(neighbors N U) : Set O) := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨t.1, (mem_ticketsOn _ _ _).mp ht, hlegal t⟩
  have hcard : (∑ i ∈ U, d i) ≤ ∑ o ∈ neighbors N U, ownerLoad g o := by
    rw [← card_ticketsOn d U, Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_le_sum
    intro o _
    apply Finset.card_le_card
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
  have hpay : (∑ o ∈ neighbors N U, ownerLoad g o) ≤
      (∑ o ∈ neighbors N U, c o) +
        ∑ o ∈ neighbors N U, (ownerLoad g o - c o) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun o _ => by omega
  have hexc : (∑ o ∈ neighbors N U, (ownerLoad g o - c o)) ≤
      ∑ o, (ownerLoad g o - c o) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intro o _ _; exact Nat.zero_le _)
  exact hcard.trans (hpay.trans (Nat.add_le_add_left (hexc.trans hE) _))

/-- Exact minimum complete-owner overflow equals the maximum cut deficit.
    Rows split into units, and every positive row has a legal owner. -/
theorem fullAllocation_iff_maximumDeficit_le {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ)
    (hN : ∀ i, 0 < d i → (N i).Nonempty) :
    FullAllocation N d c E ↔ maximumDeficit N d c ≤ E := by
  constructor
  · intro h
    exact (deficitCondition_iff_maximumDeficit_le N d c E).mp
      (deficitCondition_of_fullAllocation N d c E h)
  · intro h
    exact fullAllocation_of_reservoirAllocation N d c E hN
      ((reservoirAllocation_iff_maximumDeficit_le N d c E).mpr h)

theorem optimal_fullAllocation_exists {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ)
    (hN : ∀ i, 0 < d i → (N i).Nonempty) :
    FullAllocation N d c (maximumDeficit N d c) := by
  exact (fullAllocation_iff_maximumDeficit_le N d c _ hN).mpr le_rfl

#print axioms overflow_le_bad
#print axioms fullAllocation_of_reservoirAllocation
#print axioms deficitCondition_of_fullAllocation
#print axioms fullAllocation_iff_maximumDeficit_le
#print axioms optimal_fullAllocation_exists

/-- Actual n=11 rejected offsets, in order: 3,5,6,7,8,9.
    Owners 0 and 1 in this finite type represent offsets 1 and 2. -/
def n11Neighbors (i : Fin 6) : Finset (Fin 2) :=
  if i = 1 then {0, 1} else if i = 4 then {1} else {0}

def n11Demand (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => 840
  | 1 => 504
  | 2 => 420
  | 3 => 360
  | 4 => 315
  | _ => 280

def n11Capacity (o : Fin 2) : ℕ := if o = 0 then 1890 else 945

set_option maxRecDepth 4096 in
/-- The exact greatest cut deficit is 10 units, or 1/252 at scale 2520. -/
theorem n11_maximumDeficit :
    maximumDeficit n11Neighbors n11Demand n11Capacity = 10 := by decide

/-- Every singleton and the full row set pass. These checks alone miss
    the actual deficient proper subset certified below. -/
theorem n11_singleton_and_total_cuts :
    (∀ i : Fin 6, n11Demand i ≤ ∑ o ∈ n11Neighbors i, n11Capacity o) ∧
    ((∑ i : Fin 6, n11Demand i) = 2719) ∧
    ((∑ o ∈ neighbors n11Neighbors Finset.univ, n11Capacity o) = 2835) ∧
    ((∑ i : Fin 6, n11Demand i) ≤
      ∑ o ∈ neighbors n11Neighbors Finset.univ, n11Capacity o) := by decide

/-- Offset rows 3,6,7,9 have only owner offset 1. Their demand is 1900
    but that owner's capacity is 1890. The unused capacity at owner 2
    cannot cross this complete-neighborhood cut. -/
theorem n11_deficient_cut :
    neighbors n11Neighbors ({0, 2, 3, 5} : Finset (Fin 6)) = {0} ∧
    (∑ i ∈ ({0, 2, 3, 5} : Finset (Fin 6)), n11Demand i) = 1900 ∧
    (∑ o ∈ neighbors n11Neighbors ({0, 2, 3, 5} : Finset (Fin 6)),
      n11Capacity o) = 1890 := by decide

/-- Splitting a demand of two units across two owners of capacity one
    has zero deficit, while every unsplit assignment has excess one. -/
theorem split_row_control :
    maximumDeficit (fun _ : Fin 1 => (Finset.univ : Finset (Fin 2)))
      (fun _ => 2) (fun _ => 1) = 0 ∧
    (∀ o : Fin 2, (∑ j : Fin 2, ((if j = o then 2 else 0) - 1)) = 1) := by decide

theorem no_owner_deficit_control :
    maximumDeficit (fun _ : Fin 1 => (∅ : Finset (Fin 0)))
      (fun _ => 1) (fun _ => 0) = 1 := by decide

/-- Without a real neighbor even a sufficient reservoir does not provide
    a complete legal owner assignment. -/
theorem no_owner_prevents_full (E : ℕ) :
    ¬ FullAllocation (fun _ : Fin 1 => (∅ : Finset (Fin 0)))
      (fun _ => 1) (fun _ => 0) E := by
  rintro ⟨g, _, _⟩
  exact Fin.elim0 (g ⟨0, 0⟩)

theorem zero_demand_control :
    maximumDeficit (fun _ : Fin 1 => (∅ : Finset (Fin 0)))
      (fun _ => 0) (fun _ => 0) = 0 := by decide

#print axioms n11_maximumDeficit
#print axioms n11_singleton_and_total_cuts
#print axioms n11_deficient_cut
#print axioms split_row_control
#print axioms no_owner_deficit_control
#print axioms no_owner_prevents_full
#print axioms zero_demand_control

/-- Rows whose complete legal neighborhood is contained in one owner pool. -/
def trappedRows {I : Type u} {O : Type v}
    [Fintype I] [DecidableEq O] (N : I → Finset O) (B : Finset O) : Finset I :=
  Finset.univ.filter fun i => N i ⊆ B

def TrappedCondition {I : Type u} {O : Type v}
    [Fintype I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) : Prop :=
  ∀ B : Finset O, (∑ i ∈ trappedRows N B, d i) ≤ (∑ o ∈ B, c o) + E

/-- It suffices to check saturated cuts: for a proposed owner pool, include
    every row whose entire legal neighborhood is trapped in that pool. -/
theorem deficitCondition_iff_trappedCondition {I : Type u} {O : Type v}
    [Fintype I] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) :
    DeficitCondition N d c E ↔ TrappedCondition N d c E := by
  classical
  constructor
  · intro h B
    have hsub : neighbors N (trappedRows N B) ⊆ B := by
      intro o ho
      obtain ⟨i, hi, hio⟩ := Finset.mem_biUnion.mp ho
      exact (Finset.mem_filter.mp hi).2 hio
    have hsum : (∑ o ∈ neighbors N (trappedRows N B), c o) ≤ ∑ o ∈ B, c o :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (by intro o _ _; exact Nat.zero_le _)
    exact (h (trappedRows N B)).trans (Nat.add_le_add_right hsum E)
  · intro h U
    have hsub : U ⊆ trappedRows N (neighbors N U) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro o ho
      exact Finset.mem_biUnion.mpr ⟨i, hi, ho⟩
    have hsum : (∑ i ∈ U, d i) ≤ ∑ i ∈ trappedRows N (neighbors N U), d i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (by intro i _ _; exact Nat.zero_le _)
    exact hsum.trans (h (neighbors N U))

/-- The dual search over owner pools, rather than row subfamilies. -/
def trappedMaximumDeficit {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) : ℕ :=
  Finset.univ.powerset.sup fun B =>
    (∑ i ∈ trappedRows N B, d i) - ∑ o ∈ B, c o

theorem trappedCondition_iff_trappedMaximumDeficit_le {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ) :
    TrappedCondition N d c E ↔ trappedMaximumDeficit N d c ≤ E := by
  simp only [TrappedCondition, trappedMaximumDeficit, Finset.sup_le_iff,
    Finset.mem_powerset, Finset.subset_univ, forall_true_left]
  constructor <;> intro h B <;> have := h B <;> omega

/-- Exact equality between row-cut and owner-pool deficit formulations. -/
theorem maximumDeficit_eq_trappedMaximumDeficit {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) :
    maximumDeficit N d c = trappedMaximumDeficit N d c := by
  apply Nat.le_antisymm
  · exact (deficitCondition_iff_maximumDeficit_le N d c _).mp
      ((deficitCondition_iff_trappedCondition N d c _).mpr
        ((trappedCondition_iff_trappedMaximumDeficit_le N d c _).mpr le_rfl))
  · exact (trappedCondition_iff_trappedMaximumDeficit_le N d c _).mp
      ((deficitCondition_iff_trappedCondition N d c _).mp
        ((deficitCondition_iff_maximumDeficit_le N d c _).mpr le_rfl))

theorem fullAllocation_iff_trappedMaximumDeficit_le {I : Type u} {O : Type v}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (N : I → Finset O) (d : I → ℕ) (c : O → ℕ) (E : ℕ)
    (hN : ∀ i, 0 < d i → (N i).Nonempty) :
    FullAllocation N d c E ↔ trappedMaximumDeficit N d c ≤ E := by
  rw [← maximumDeficit_eq_trappedMaximumDeficit]
  exact fullAllocation_iff_maximumDeficit_le N d c E hN

#print axioms deficitCondition_iff_trappedCondition
#print axioms trappedCondition_iff_trappedMaximumDeficit_le
#print axioms maximumDeficit_eq_trappedMaximumDeficit
#print axioms fullAllocation_iff_trappedMaximumDeficit_le

end Erdos460.WeightedHall
