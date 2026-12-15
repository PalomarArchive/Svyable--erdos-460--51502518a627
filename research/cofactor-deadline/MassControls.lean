import DeadlineMass
import SupportControls

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.MassControls
open Erdos460.Acquisition Erdos460.DeadlineEnvelope Erdos460.ExactQuestions
open Erdos460.DeadlineMass Erdos460.SupportControls

private theorem selected_row_gain {n k a : Nat}
    (ha : 0 < a) (han : a < n) (has : selected n a)
    (hnot : ¬ ForcedFrom n (deadlineUpper n k) a) :
    deadlineT n k + recip a ≤ S n := by
  apply support_mass_bonus (n := n) (D := a)
    (fun d => d*d < n ∧ ForcedFrom n (deadlineUpper n k) d)
    (fun d => d = a)
  · intro d _ _ hd
    let tau := owner n (selected n)
    have hl : Ledger n tau :=
      schedule_to_ledger (greedy_to_schedule (selected_greedy n))
    have hf := deadline_lower_sound hl k hd.2
    exact (greedy_iff_fresh (selected_greedy n) d).mpr hf
  · exact ⟨a,ha,han,has,rfl,Nat.le_refl a⟩
  · intro d hd he
    subst d
    exact hnot hd.2

private theorem strict_of_positive_bonus {a b c : Rat}
    (hp : 0 < c) (h : a+c ≤ b) : a < b := by
  apply Rat.lt_iff_le_and_not_ge.mpr
  constructor
  · have hh : a+0 ≤ a+c := Rat.add_le_add_left.mpr (Rat.le_of_lt hp)
    rw [Rat.add_zero] at hh
    exact Rat.le_trans hh h
  · intro hbad
    have hh := Rat.le_trans h hbad
    have hzero : a+c ≤ a+0 := by simpa only [Rat.add_zero] using hh
    exact (Rat.lt_iff_le_and_not_ge.mp hp).2 (Rat.add_le_add_left.mp hzero)

/-- The new selected row supplies a positive reciprocal contribution
outside the entire old one-round strict-square-root lower envelope. -/
theorem strict_mass_gain_4469 :
    deadlineT 4469 1 + recip 58 ≤ S 4469 :=
  selected_row_gain (by decide) (by decide) actual_selection_58
    strict_lower_gain_4469.2.2

theorem strict_mass_comparison_4469 : deadlineT 4469 1 < S 4469 := by
  have hp : 0 < recip 58 := by
    unfold recip
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.natCast_lt_natCast.mpr (by decide : 0 < 58))
  exact strict_of_positive_bonus hp strict_mass_gain_4469

private theorem selected_three_one : selected 3 1 := by
  exact deep_forced (by decide) (by decide : 1 ≤ 1)
    (fun p hp _ => hp.1)

/-- A complete small anchored cost, including the terminal unit row. -/
theorem full_cost_three : S 3 = harmonic [1,2] := by
  have h1 := selected_three_one
  have h2 : selected 3 2 :=
    (greedy_iff_fresh (selected_greedy 3) 2).mpr (unit_mark_selected (by decide))
  unfold S greedyCost greedySupport
  rw [show List.range 3 = [0,1,2] by decide]
  simp [h1,h2]

def repeatedTicket : Ticket := ⟨1,fun d => d = 1⟩

/-- Every ticket can be individually valid while duplicated support
makes the additive bound false, at an actual complete endpoint. -/
theorem repeated_valid_ticket_overcounts :
    repeatedTicket.Valid 3 ∧
      ¬ repeatedTicket.Disjoint repeatedTicket ∧
      S 3 < familyCredit [repeatedTicket,repeatedTicket] := by
  refine ⟨⟨1,by decide,by decide,selected_three_one,rfl,by decide⟩,?_,?_⟩
  · intro hd
    exact hd 1 rfl rfl
  · rw [full_cost_three]
    decide +kernel

#print axioms strict_mass_gain_4469
#print axioms strict_mass_comparison_4469
#print axioms full_cost_three
#print axioms repeated_valid_ticket_overcounts

end Erdos460.MassControls
