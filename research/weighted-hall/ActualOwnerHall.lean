import WeightedHall
import AcquisitionFixedPoint

set_option warningAsError true

namespace Erdos460.ActualOwnerHall

open Erdos460.Acquisition Erdos460.WeightedHall

/-- Every eligible positive earlier owner at this one endpoint.
The existential ranges over all prime labels; no preferred blocker is chosen. -/
noncomputable def actualNeighborhood (n : Nat) (tau : Nat → Nat) (a : Nat) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun b =>
    0 < b.val ∧ b.val < a ∧
      ∃ q, Prime q ∧ q ∣ n-a ∧ tau q = b.val

theorem mem_actualNeighborhood {n a : Nat} {tau : Nat → Nat} {b : Fin n} :
    b ∈ actualNeighborhood n tau a ↔
      0 < b.val ∧ b.val < a ∧
        ∃ q, Prime q ∧ q ∣ n-a ∧ tau q = b.val := by
  classical
  simp [actualNeighborhood]

/-- The complete prime-label graph equals the actual selected gcd graph. -/
theorem actualNeighborhood_iff_gcd {n a : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ha : a < n) (b : Fin n) :
    b ∈ actualNeighborhood n tau a ↔
      0 < b.val ∧ b.val < a ∧ Fresh n tau b.val ∧
        ¬ Nat.Coprime (n-a) (n-b.val) := by
  rw [mem_actualNeighborhood]
  constructor
  · rintro ⟨hb,hba,q,hq,hqa,he⟩
    have howner := ((ledger_to_schedule h).owns q hq b.val b.isLt).mp he
    exact ⟨hb,hba,howner.1,
      Nat.not_coprime_of_dvd_of_dvd hq.1 hqa howner.2⟩
  · rintro ⟨hb,hba,hfresh,hnc⟩
    have hgpos := Nat.gcd_pos_of_pos_left (n-b.val) (by omega : 0 < n-a)
    have hg : 1 < Nat.gcd (n-a) (n-b.val) := by
      change Nat.gcd (n-a) (n-b.val) ≠ 1 at hnc
      omega
    obtain ⟨q,hq,hqg⟩ := prime_factor hg
    have hqa := Nat.dvd_trans hqg (Nat.gcd_dvd_left (n-a) (n-b.val))
    have hqb := Nat.dvd_trans hqg (Nat.gcd_dvd_right (n-a) (n-b.val))
    exact ⟨hb,hba,q,hq,hqa,
      ((ledger_to_schedule h).owns q hq b.val b.isLt).mpr ⟨hfresh,hqb⟩⟩

/-- A rejected row coprime to the anchor has a genuine positive earlier owner. -/
theorem actualNeighborhood_nonempty {n a : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ha : a < n) (hrejected : ¬ Fresh n tau a)
    (hanchor : Nat.Coprime (n-a) n) :
    (actualNeighborhood n tau a).Nonempty := by
  classical
  have hex : ∃ q, Prime q ∧ q ∣ n-a ∧ tau q < a := by
    by_contra hn
    apply hrejected
    refine ⟨ha,?_⟩
    intro q hq hqa
    by_contra hlate
    exact hn ⟨q,hq,hqa,by omega⟩
  obtain ⟨q,hq,hqa,hqt⟩ := hex
  have hpos : 0 < tau q := by
    by_contra hp
    have hz : tau q = 0 := by omega
    have hqn := (anchor_owner (ledger_to_schedule h) (by omega) hq).mp hz
    exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqa hqn hanchor
  refine ⟨⟨tau q,by omega⟩,?_⟩
  exact mem_actualNeighborhood.mpr ⟨hpos,hqt,q,hq,hqa,rfl⟩

/-- Exact minimum shared-owner excess for arbitrary finite row families
from the SAME strict anchored history. Repeated offsets may retain distinct labels. -/
theorem actual_fullAllocation_iff {I : Type} [Fintype I] [DecidableEq I]
    {n : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (offset : I → Nat) (demand : I → Nat) (capacity : Fin n → Nat) (E : Nat)
    (hrow : ∀ i, 0 < demand i →
      offset i < n ∧ ¬ Fresh n tau (offset i) ∧ Nat.Coprime (n-offset i) n) :
    FullAllocation (fun i => actualNeighborhood n tau (offset i)) demand capacity E ↔
      maximumDeficit (fun i => actualNeighborhood n tau (offset i)) demand capacity ≤ E := by
  apply fullAllocation_iff_maximumDeficit_le
  intro i hi
  exact actualNeighborhood_nonempty h (hrow i hi).1
    (hrow i hi).2.1 (hrow i hi).2.2

theorem actual_optimal_allocation {I : Type} [Fintype I] [DecidableEq I]
    {n : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (offset : I → Nat) (demand : I → Nat) (capacity : Fin n → Nat)
    (hrow : ∀ i, 0 < demand i →
      offset i < n ∧ ¬ Fresh n tau (offset i) ∧ Nat.Coprime (n-offset i) n) :
    FullAllocation (fun i => actualNeighborhood n tau (offset i)) demand capacity
      (maximumDeficit (fun i => actualNeighborhood n tau (offset i)) demand capacity) :=
  (actual_fullAllocation_iff h offset demand capacity _ hrow).mpr le_rfl

theorem actual_fullAllocation_trapped_iff {I : Type} [Fintype I] [DecidableEq I]
    {n : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (offset : I → Nat) (demand : I → Nat) (capacity : Fin n → Nat) (E : Nat)
    (hrow : ∀ i, 0 < demand i →
      offset i < n ∧ ¬ Fresh n tau (offset i) ∧ Nat.Coprime (n-offset i) n) :
    FullAllocation (fun i => actualNeighborhood n tau (offset i)) demand capacity E ↔
      trappedMaximumDeficit (fun i => actualNeighborhood n tau (offset i)) demand capacity ≤ E := by
  rw [← maximumDeficit_eq_trappedMaximumDeficit]
  exact actual_fullAllocation_iff h offset demand capacity E hrow

def fixtureSelected (a : Nat) : Prop := a ∈ [0,1,2,4,10]

private theorem n11_finite_rule :
    ∀ d : Fin 11, fixtureSelected d.val ↔
      ∀ a : Fin d.val, fixtureSelected a.val →
        Nat.Coprime (11-d.val) (11-a.val) := by
  unfold fixtureSelected
  decide

/-- This fixture satisfies the actual infinite-quantifier greedy predicate. -/
theorem n11_greedy : Greedy 11 fixtureSelected := by
  intro d
  constructor
  · intro hd
    have hdn : d < 11 := by
      simp [fixtureSelected] at hd
      omega
    refine ⟨hdn,?_⟩
    intro a ha hsa
    exact ((n11_finite_rule ⟨d,hdn⟩).mp hd) ⟨a,ha⟩ hsa
  · rintro ⟨hd,hprev⟩
    apply (n11_finite_rule ⟨d,hd⟩).mpr
    intro a hsa
    exact hprev a.val a.isLt hsa

/-- Complete earlier positive gcd neighborhoods of all rejected rows. -/
def fixtureOwners (a : Nat) : List Nat :=
  [0,1,2,4,10].filter fun b => 0 < b && b < a && Nat.gcd (11-a) (11-b) != 1

theorem n11_complete_graph :
    ([3,5,6,7,8,9].map fixtureOwners) = [[1],[1,2],[1],[1],[2],[1]] := by decide

theorem n11_rows_are_all_seedfree_rejections :
    ((List.range 11).filter fun a =>
      0 < a && !([0,1,2,4,10].contains a) && Nat.gcd (11-a) 11 == 1) =
      [3,5,6,7,8,9] := by decide

def n11RowOffset (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 3
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | _ => 9

theorem n11_graph_transport :
    ∀ i : Fin 6,
      (n11Neighbors i).image (fun o : Fin 2 => o.val + 1) =
        (fixtureOwners (n11RowOffset i)).toFinset := by decide

theorem n11_exact_scaling :
    (∀ i : Fin 6, n11Demand i * n11RowOffset i = 2520) ∧
    (∀ o : Fin 2, n11Capacity o * (o.val + 1) * 4 = 3 * 2520) := by decide

#print axioms actualNeighborhood_iff_gcd
#print axioms actualNeighborhood_nonempty
#print axioms actual_fullAllocation_iff
#print axioms actual_optimal_allocation
#print axioms actual_fullAllocation_trapped_iff
#print axioms n11_greedy
#print axioms n11_complete_graph
#print axioms n11_rows_are_all_seedfree_rejections
#print axioms n11_graph_transport
#print axioms n11_exact_scaling

end Erdos460.ActualOwnerHall
