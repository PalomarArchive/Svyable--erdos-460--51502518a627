import DeadlineSupport

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.SupportControls
open Erdos460.Acquisition Erdos460.DeadlineEnvelope Erdos460.ExactQuestions
open Erdos460.DeadlineSupport

private def primeTest (p : Nat) : Bool :=
  decide (1 < p) && (List.range (p+1)).all
    (fun d => decide (d ∣ p → d = 1 ∨ d = p))

private theorem primeTest_sound {p : Nat} (h : primeTest p = true) : Prime p := by
  unfold primeTest at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by have := h.1; omega : 0 < p) hd
  exact h.2 d (List.mem_range.mpr (by omega)) hd

private theorem prime_two : Prime 2 := primeTest_sound (by decide)
private theorem prime_three : Prime 3 := primeTest_sound (by decide)
private theorem prime_seven : Prime 7 := primeTest_sound (by decide)
private theorem prime_eleven : Prime 11 := primeTest_sound (by decide)
private theorem prime_thirteen : Prime 13 := primeTest_sound (by decide)
private theorem prime_31 : Prime 31 := primeTest_sound (by decide)
set_option maxRecDepth 2048 in
private theorem prime_401 : Prime 401 := primeTest_sound (by decide)

private theorem prime_dvd_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hc : Nat.Coprime p a := by
      change Nat.gcd p a = 1
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with he | he
      · exact he
      · exact False.elim (ha (he ▸ Nat.gcd_dvd_right p a))
    exact hc.dvd_of_dvd_mul_left h

private theorem prime_eq_of_dvd {p q : Nat} (hp : Prime p) (hq : Prime q)
    (h : p ∣ q) : p = q := by
  rcases hq.2 p h with he | he
  · have := hp.1
    omega
  · exact he

private theorem no_large_predecessor {n d p a : Nat}
    (hn : d < n) (ha : a < d) (hp : d < p)
    (hpd : p ∣ n-d) (hpa : p ∣ n-a) : False := by
  have hg := Nat.dvd_sub hpa hpd
  rw [show n-a-(n-d)=d-a by omega] at hg
  have hle := Nat.le_of_dvd (by omega : 0 < d-a) hg
  omega

private theorem not_clean_of_hit {n p d q a : Nat}
    (hq : Prime q) (hne : q ≠ p) (hqd : q ∣ n-d)
    (ha : Candidate n a) (hlt : a < d) (hqa : q ∣ n-a) :
    ¬ CleanExcept n (Candidate n) p d := by
  intro hc
  exact hc.2.2.2 q hq hne hqd a ha.1 hlt ha hqa

private theorem clean_seven_4469 : CleanExcept 4469 (Candidate 4469) 7 10 := by
  refine ⟨⟨by decide,by decide,by decide⟩,prime_seven,by decide,?_⟩
  intro q hq hne hqd a ha hlt _ hqa
  change q ∣ 7*(7*(7*13)) at hqd
  rcases prime_dvd_mul hq hqd with h7 | hh
  · exact hne (prime_eq_of_dvd hq prime_seven h7)
  · rcases prime_dvd_mul hq hh with h7 | hh
    · exact hne (prime_eq_of_dvd hq prime_seven h7)
    · rcases prime_dvd_mul hq hh with h7 | h13
      · exact hne (prime_eq_of_dvd hq prime_seven h7)
      · have he := prime_eq_of_dvd hq prime_thirteen h13
        subst q
        exact no_large_predecessor (by decide : 10 < 4469) hlt
          (by decide) (by decide) hqa

private theorem clean_two_4469 : CleanExcept 4469 (Candidate 4469) 2 1 := by
  refine ⟨⟨by decide,by decide,by decide⟩,prime_two,by decide,?_⟩
  intro q _ _ _ a ha hlt
  omega

private theorem clean_three_4469 : CleanExcept 4469 (Candidate 4469) 3 2 := by
  refine ⟨⟨by decide,by decide,by decide⟩,prime_three,by decide,?_⟩
  intro q hq _ hqd a ha hlt _ hqa
  have he : a = 1 := by omega
  subst a
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqd hqa (by decide)

/-- The old deadline upper set really keeps row 36. Every possible
earlier deadline of 11, 13 or 31 has another possible predecessor. -/
theorem old_upper_keeps_36 :
    Pruned 4469 (Candidate 4469) 36 := by
  have hd : Candidate 4469 36 := ⟨by decide,by decide,by decide⟩
  refine ⟨hd,hd,?_⟩
  intro p hp hpd e he hc
  have hepos := hc.1.1
  have hpe := hc.2.2.1
  change p ∣ 11*(13*31) at hpd
  rcases prime_dvd_mul hp hpd with h11 | hh
  · have hp11 := prime_eq_of_dvd hp prime_eleven h11
    subst p
    have hg := Nat.dvd_sub hpe (by decide : 11 ∣ 4469-36)
    rw [show 4469-e-(4469-36)=36-e by omega] at hg
    have hcases : e=3 ∨ e=14 ∨ e=25 := by omega
    rcases hcases with h3 | h14 | h25
    · subst e
      exact not_clean_of_hit prime_two (by decide) (by decide : 2 ∣ 4469-3)
        (⟨by decide,by decide,by decide⟩ : Candidate 4469 1)
        (by decide) (by decide) hc
    · subst e
      exact not_clean_of_hit prime_three (by decide) (by decide : 3 ∣ 4469-14)
        (⟨by decide,by decide,by decide⟩ : Candidate 4469 2)
        (by decide) (by decide) hc
    · subst e
      exact not_clean_of_hit prime_two (by decide) (by decide : 2 ∣ 4469-25)
        (⟨by decide,by decide,by decide⟩ : Candidate 4469 1)
        (by decide) (by decide) hc
  · rcases prime_dvd_mul hp hh with h13 | h31
    · have hp13 := prime_eq_of_dvd hp prime_thirteen h13
      subst p
      have hg := Nat.dvd_sub hpe (by decide : 13 ∣ 4469-36)
      rw [show 4469-e-(4469-36)=36-e by omega] at hg
      have hcases : e=10 ∨ e=23 := by omega
      rcases hcases with h10 | h23
      · subst e
        exact not_clean_of_hit prime_seven (by decide) (by decide : 7 ∣ 4469-10)
          (⟨by decide,by decide,by decide⟩ : Candidate 4469 3)
          (by decide) (by decide) hc
      · subst e
        exact not_clean_of_hit prime_two (by decide) (by decide : 2 ∣ 4469-23)
          (⟨by decide,by decide,by decide⟩ : Candidate 4469 1)
          (by decide) (by decide) hc
    · have hp31 := prime_eq_of_dvd hp prime_31 h31
      subst p
      have hg := Nat.dvd_sub hpe (by decide : 31 ∣ 4469-36)
      rw [show 4469-e-(4469-36)=36-e by omega] at hg
      have he5 : e=5 := by omega
      subst e
      exact not_clean_of_hit prime_two (by decide) (by decide : 2 ∣ 4469-5)
        (⟨by decide,by decide,by decide⟩ : Candidate 4469 1)
        (by decide) (by decide) hc

/-- 7 must be owned at row 3 or row 10. Row 36 conflicts with the
first alternative through 11 and the second through 13. -/
private theorem clash_36 (a : Nat)
    (ha : OwnerSupport 4469 (Candidate 4469) 7 10 a) :
    ¬ Compatible 4469 a 36 := by
  obtain ⟨hapos,han,hale,_,had⟩ := ha
  have hg := Nat.dvd_sub had (by decide : 7 ∣ 4469-10)
  rw [show 4469-a-(4469-10)=10-a by omega] at hg
  have hcases : a=3 ∨ a=10 := by omega
  rcases hcases with h3 | h10
  · subst a
    exact (by decide : ¬ (3=36 ∨ Nat.Coprime (4469-3) (4469-36)))
  · subst a
    exact (by decide : ¬ (10=36 ∨ Nat.Coprime (4469-10) (4469-36)))

theorem new_upper_excludes_36 :
    ¬ SupportPruned 4469 (Candidate 4469) 36 := by
  intro hs
  obtain ⟨a,ha,hcompat⟩ := hs.2 7 10 clean_seven_4469
  exact clash_36 a ha hcompat

/-- Same-input strict gain, inside the strict square-root prefix. -/
theorem strict_support_gain_4469 :
    36*36 < 4469 ∧ Pruned 4469 (Candidate 4469) 36 ∧
      ¬ SupportPruned 4469 (Candidate 4469) 36 :=
  ⟨by decide,old_upper_keeps_36,new_upper_excludes_36⟩

theorem actual_rejection_4469 : ¬ selected 4469 36 := by
  let tau := owner 4469 (selected 4469)
  have hl : Ledger 4469 tau :=
    schedule_to_ledger (greedy_to_schedule (selected_greedy 4469))
  intro hs
  have hf := (greedy_iff_fresh (selected_greedy 4469) 36).mp hs
  exact cofactor_support_conflict hl (candidate_sound_upper hl)
    clean_seven_4469 clash_36 hf

/-- Removing the disjunctively blocked row 36 exposes row 58.
Its only small factor is 11; every earlier 11-row is excluded. -/
theorem support_forces_58 :
    ForcedFrom 4469 (SupportPruned 4469 (Candidate 4469)) 58 := by
  refine ⟨⟨by decide,by decide,by decide⟩,?_⟩
  intro p hp hpd a ha hlt hu hpa
  change p ∣ 11*401 at hpd
  rcases prime_dvd_mul hp hpd with h11 | h401
  · have hp11 := prime_eq_of_dvd hp prime_eleven h11
    subst p
    have hg := Nat.dvd_sub hpa (by decide : 11 ∣ 4469-58)
    rw [show 4469-a-(4469-58)=58-a by omega] at hg
    have hcases : a=3 ∨ a=14 ∨ a=25 ∨ a=36 ∨ a=47 := by omega
    rcases hcases with h3 | h14 | h25 | h36 | h47
    · subst a
      exact hu.1.2.2 2 prime_two (by decide) 1 (by decide) clean_two_4469
    · subst a
      exact hu.1.2.2 3 prime_three (by decide) 2 (by decide) clean_three_4469
    · subst a
      exact hu.1.2.2 2 prime_two (by decide) 1 (by decide) clean_two_4469
    · subst a
      exact new_upper_excludes_36 hu
    · subst a
      exact hu.1.2.2 2 prime_two (by decide) 1 (by decide) clean_two_4469
  · have hp401 := prime_eq_of_dvd hp prime_401 h401
    subst p
    exact no_large_predecessor (by decide : 58 < 4469) hlt
      (by decide) (by decide) hpa

theorem strict_lower_gain_4469 :
    58*58 < 4469 ∧
      ForcedFrom 4469 (SupportPruned 4469 (Candidate 4469)) 58 ∧
      ¬ ForcedFrom 4469 (Pruned 4469 (Candidate 4469)) 58 := by
  refine ⟨by decide,support_forces_58,?_⟩
  intro hf
  exact hf.2 11 prime_eleven (by decide) 36 (by decide) (by decide)
    old_upper_keeps_36 (by decide)

theorem actual_selection_58 : selected 4469 58 := by
  let tau := owner 4469 (selected 4469)
  have hl : Ledger 4469 tau :=
    schedule_to_ledger (greedy_to_schedule (selected_greedy 4469))
  have hf := forced_from_sound hl
    (support_pruned_sound hl (candidate_sound_upper hl)) support_forces_58
  exact (greedy_iff_fresh (selected_greedy 4469) 58).mpr hf

/-- Self-ownership must be permitted in compatibility: a selected
row is not coprime to itself when its mark exceeds one. -/
theorem self_owner_exception :
    CleanExcept 3 (Candidate 3) 2 1 ∧
      OwnerSupport 3 (Candidate 3) 2 1 1 ∧
      Compatible 3 1 1 ∧ ¬ Nat.Coprime (3-1) (3-1) ∧ selected 3 1 := by
  refine ⟨?_,?_,Or.inl rfl,by decide,?_⟩
  · refine ⟨⟨by decide,by decide,by decide⟩,prime_two,by decide,?_⟩
    intro q _ _ _ a ha hlt
    omega
  · exact ⟨by decide,by decide,by decide,⟨by decide,by decide,by decide⟩,by decide⟩
  · exact deep_forced (by decide) (by decide : 1 ≤ 1)
      (fun p hp _ => by have := hp.1; omega)

#print axioms old_upper_keeps_36
#print axioms new_upper_excludes_36
#print axioms strict_support_gain_4469
#print axioms actual_rejection_4469
#print axioms support_forces_58
#print axioms strict_lower_gain_4469
#print axioms actual_selection_58
#print axioms self_owner_exception

end Erdos460.SupportControls

