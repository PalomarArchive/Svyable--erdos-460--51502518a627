import AcquisitionFixedPoint
import Init.Data.Rat.Lemmas

/-!
The scalar budget obtained by replacing every earlier owner with the
single estimate #(owners below B) <= (B-1)*S contains no information
beyond S >= 1. This module proves the barrier over exact rationals and
for arbitrary nonnegative finite combinations. It also proves S >= 1
for the actual strict anchored greedy model imported above.

The substitution L = log n / log(Y+1) is a written real specialization,
not an analytic theorem in this core-only module.
-/
set_option warningAsError true

namespace Erdos460.ScalarBudgetBarrier
open Erdos460.Acquisition

/-- The first positive offset is always selected, including n = 2. -/
theorem greedy_one {n : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hn : 2 ≤ n) : S 1 := by
  apply (hG 1).mpr
  refine ⟨by omega, ?_⟩
  intro a ha _
  have ha0 : a = 0 := by omega
  subst a
  simp only [Nat.sub_zero]
  change Nat.gcd (n-1) n = 1
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right (n-1) n)
    (Nat.gcd_dvd_left (n-1) n)
  rw [show n-(n-1) = 1 by omega] at hd
  exact Nat.dvd_one.mp hd

theorem one_mem_support {n : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hn : 2 ≤ n) : 1 ∈ greedySupport n S := by
  classical
  unfold greedySupport
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨by omega, greedy_one hG hn⟩

private def reciprocal (d : Nat) : Rat := 1/(d : Rat)

private theorem reciprocal_nonneg (d : Nat) : 0 ≤ reciprocal d := by
  by_cases hd : d = 0
  · subst d
    unfold reciprocal
    decide +kernel
  · have hd' : 0 < (d : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hd)
    simpa [reciprocal, Rat.div_def] using Rat.le_of_lt (Rat.inv_pos.mpr hd')

private theorem harmonic_nonneg : ∀ ds : List Nat, 0 ≤ harmonic ds
  | [] => by decide +kernel
  | d::ds => by
      change 0 ≤ reciprocal d + harmonic ds
      exact Rat.add_nonneg (reciprocal_nonneg d) (harmonic_nonneg ds)

private theorem reciprocal_le_harmonic (d : Nat) :
    ∀ ds : List Nat, d ∈ ds → reciprocal d ≤ harmonic ds
  | [], hd => by cases hd
  | b::bs, hd => by
      change reciprocal d ≤ reciprocal b + harmonic bs
      rcases List.mem_cons.mp hd with he | ht
      · subst b
        have hh : reciprocal d+0 ≤ reciprocal d+harmonic bs :=
          Rat.add_le_add_left.mpr (harmonic_nonneg bs)
        simpa only [Rat.add_zero] using hh
      · have hh : harmonic bs ≤ reciprocal b+harmonic bs := by
          simpa only [Rat.zero_add] using
            (Rat.add_le_add_right.mpr (reciprocal_nonneg b) :
              0+harmonic bs ≤ reciprocal b+harmonic bs)
        exact Rat.le_trans (reciprocal_le_harmonic d bs ht) hh

/-- Exact rational reciprocal cost of the full strict scan is at least 1. -/
theorem greedy_cost_ge_one {n : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hn : 2 ≤ n) : (1 : Rat) ≤ greedyCost n S := by
  have hh := reciprocal_le_harmonic 1 (greedySupport n S) (one_mem_support hG hn)
  have he : reciprocal 1 = (1 : Rat) := by decide +kernel
  rw [he] at hh
  exact hh

theorem ledger_cost_ge_one {n : Nat} {tau : Nat → Nat}
    (hL : Ledger n tau) (hn : 2 ≤ n) : (1 : Rat) ≤ ledgerCost n tau := by
  rw [cost_eq hL]
  exact greedy_cost_ge_one (schedule_to_greedy (ledger_to_schedule hL)) hn

/-- Scalar envelope: it already follows from the baseline C >= 1. -/
theorem scalar_budget {K B C L : Rat}
    (hK : K ≤ B) (hB : 1 ≤ B) (hC : 1 ≤ C) (hL : 1 ≤ L) :
    K ≤ (1+(B-1)*C)*L := by
  have hB0 : 0 ≤ B-1 := (Rat.le_iff_sub_nonneg 1 B).mp hB
  have hm : (B-1)*1 ≤ (B-1)*C :=
    Rat.mul_le_mul_of_nonneg_left hC hB0
  have hb : B ≤ 1+(B-1)*C := by
    have hh : 1+(B-1)*1 ≤ 1+(B-1)*C := Rat.add_le_add_left.mpr hm
    have he : 1+(B-1)*1 = B := by
      rw [Rat.mul_one, Rat.add_comm (1 : Rat) (B-1), Rat.sub_add_cancel]
    rwa [he] at hh
  have h0 : 0 ≤ 1+(B-1)*C :=
    Rat.le_trans (Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 1) hB) hb
  have hh : 1+(B-1)*C ≤ (1+(B-1)*C)*L := by
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hL h0
  exact Rat.le_trans hK (Rat.le_trans hb hh)

/-- Every such test accepts the unit-cost point itself. -/
theorem unit_feasible {K B L : Rat}
    (hK : K ≤ B) (hB : 1 ≤ B) (hL : 1 ≤ L) :
    K ≤ (1+(B-1)*(1 : Rat))*L :=
  scalar_budget hK hB Rat.le_refl hL

def mass (w : Nat → Rat) : List Nat → Rat
  | [] => 0
  | i::is => w i + mass w is

private theorem mass_mono (v w : Nat → Rat) : ∀ is : List Nat,
    (∀ i ∈ is, v i ≤ w i) → mass v is ≤ mass w is
  | [], _ => Rat.le_refl
  | i::is, h => Rat.le_trans
      (Rat.add_le_add_right.mpr (h i (by simp)))
      (Rat.add_le_add_left.mpr (mass_mono v w is (fun j hj => h j (by simp [hj]))))

/-- Arbitrary nonnegative combinations retain the same scalar barrier.
Indices may repeat; no independent prime or owner inventory is assumed. -/
theorem conic_budget (C : Rat) (hC : 1 ≤ C) (is : List Nat)
    (K B L coeff : Nat → Rat)
    (h : ∀ i ∈ is, K i ≤ B i ∧ 1 ≤ B i ∧ 1 ≤ L i ∧ 0 ≤ coeff i) :
    mass (fun i => coeff i*K i) is ≤
      mass (fun i => coeff i*((1+(B i-1)*C)*L i)) is := by
  apply mass_mono
  intro i hi
  have hh := h i hi
  exact Rat.mul_le_mul_of_nonneg_left
    (scalar_budget hh.1 hh.2.1 hC hh.2.2.1) hh.2.2.2

theorem conic_unit_feasible (is : List Nat) (K B L coeff : Nat → Rat)
    (h : ∀ i ∈ is, K i ≤ B i ∧ 1 ≤ B i ∧ 1 ≤ L i ∧ 0 ≤ coeff i) :
    mass (fun i => coeff i*K i) is ≤
      mass (fun i => coeff i*((1+(B i-1)*(1 : Rat))*L i)) is :=
  conic_budget 1 Rat.le_refl is K B L coeff h

/-- No family of separate scalar tests can imply a strict improvement over 1. -/
theorem no_strict_scalar_separation (is : List Nat) (K B L : Nat → Rat)
    (h : ∀ i ∈ is, K i ≤ B i ∧ 1 ≤ B i ∧ 1 ≤ L i) :
    ¬ (∀ C : Rat, (∀ i ∈ is, K i ≤ (1+(B i-1)*C)*L i) → 1 < C) := by
  intro hc
  have hu : ∀ i ∈ is, K i ≤ (1+(B i-1)*(1 : Rat))*L i := by
    intro i hi
    have hh := h i hi
    exact unit_feasible hh.1 hh.2.1 hh.2.2
  exact Rat.lt_irrefl (hc 1 hu)

theorem no_strict_conic_separation (is : List Nat) (K B L coeff : Nat → Rat)
    (h : ∀ i ∈ is, K i ≤ B i ∧ 1 ≤ B i ∧ 1 ≤ L i ∧ 0 ≤ coeff i) :
    ¬ (∀ C : Rat,
      (mass (fun i => coeff i*K i) is ≤
        mass (fun i => coeff i*((1+(B i-1)*C)*L i)) is) → 1 < C) := by
  intro hc
  exact Rat.lt_irrefl (hc 1 (conic_unit_feasible is K B L coeff h))

/-- The coarse scalar inequality is automatic for the ACTUAL same-n cost. -/
theorem actual_scalar_budget {n : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hn : 2 ≤ n) {K B L : Rat}
    (hK : K ≤ B) (hB : 1 ≤ B) (hL : 1 ≤ L) :
    K ≤ (1+(B-1)*greedyCost n S)*L :=
  scalar_budget hK hB (greedy_cost_ge_one hG hn) hL

theorem actual_conic_budget {n : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hn : 2 ≤ n) (is : List Nat) (K B L coeff : Nat → Rat)
    (h : ∀ i ∈ is, K i ≤ B i ∧ 1 ≤ B i ∧ 1 ≤ L i ∧ 0 ≤ coeff i) :
    mass (fun i => coeff i*K i) is ≤
      mass (fun i => coeff i*((1+(B i-1)*greedyCost n S)*L i)) is :=
  conic_budget _ (greedy_cost_ge_one hG hn) is K B L coeff h

/-- Distinct positive demanded offsets through B have cardinality at most B. -/
theorem distinct_positive_card {B : Nat} {ds : List Nat}
    (hn : ds.Nodup) (h : ∀ d ∈ ds, 0 < d ∧ d ≤ B) :
    ds.length ≤ B := by
  let f := fun d : Nat => d-1
  have hnd : (ds.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro a b ha hb hne he
    have ha' := h a ha
    have hb' := h b hb
    dsimp [f] at he
    exact hne (by omega)
  have hsub : ds.map f ⊆ List.range B := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have hh := h d hd
    rw [List.mem_range]
    dsimp [f]
    omega
  simpa only [List.length_map, List.length_range] using hnd.length_le_of_subset hsub

/-- Point-form specialization: no blocker or ownership information is needed
to obtain the old scalar budget from an actual greedy scan. -/
theorem actual_point_budget {n B : Nat} {S : Nat → Prop} {ds : List Nat}
    (hG : Greedy n S) (hn : 2 ≤ n) (hB : 1 ≤ B)
    (hds : ds.Nodup) (hd : ∀ d ∈ ds, 0 < d ∧ d ≤ B)
    {L : Rat} (hL : 1 ≤ L) :
    (ds.length : Rat) ≤ (1+((B : Rat)-1)*greedyCost n S)*L :=
  actual_scalar_budget hG hn
    (Rat.natCast_le_natCast.mpr (distinct_positive_card hds hd))
    (Rat.natCast_le_natCast.mpr hB) hL

theorem positive_control :
    (3 : Rat) ≤ (1+(4-1)*(1 : Rat))*(3/2 : Rat) := by decide +kernel

theorem boundary_control :
    (1 : Rat) = (1+(1-1)*(37/5 : Rat))*(1 : Rat) ∧
      harmonic [1] = (1 : Rat) := by decide +kernel

/-- Dropping K<=B, C>=1, L>=1, or B>=1 can break the scalar claim. -/
theorem hypothesis_falsifiers :
    ¬ ((3 : Rat) ≤ (1+(2-1)*(1 : Rat))*(1 : Rat)) ∧
    ¬ ((2 : Rat) ≤ (1+(2-1)*(1/2 : Rat))*(1 : Rat)) ∧
    ¬ ((2 : Rat) ≤ (1+(2-1)*(1 : Rat))*(1/2 : Rat)) ∧
    ¬ ((0 : Rat) ≤ (1+(0-1)*(2 : Rat))*(1 : Rat)) := by decide +kernel

theorem nonnegative_coefficients_required :
    ¬ ((-1 : Rat)*(1 : Rat) ≤ (-1 : Rat)*((1+(2-1)*(1 : Rat))*(1 : Rat))) :=
  by decide +kernel

#print axioms greedy_one
#print axioms one_mem_support
#print axioms greedy_cost_ge_one
#print axioms ledger_cost_ge_one
#print axioms scalar_budget
#print axioms unit_feasible
#print axioms conic_budget
#print axioms conic_unit_feasible
#print axioms no_strict_scalar_separation
#print axioms no_strict_conic_separation
#print axioms actual_scalar_budget
#print axioms actual_conic_budget
#print axioms distinct_positive_card
#print axioms actual_point_budget
#print axioms positive_control
#print axioms boundary_control
#print axioms hypothesis_falsifiers
#print axioms nonnegative_coefficients_required
end Erdos460.ScalarBudgetBarrier
