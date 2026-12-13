import ExactQuestions
set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.DeadlineControls
open Erdos460.Acquisition Erdos460.DeadlineEnvelope Erdos460.ExactQuestions

private theorem prime_two : Prime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hpos : 0 < d := by
    by_cases h : d=0
    · subst d
      simp at hd
    · omega
  omega

/-- Earliest real counterexample to "every clean-except row is selected":
n=5, mark 2 at offset 3, already blocked by mark 4 at offset 1. -/
theorem clean_row_not_selected :
    CleanExcept 5 (Candidate 5) 2 3 ∧ ¬ selected 5 3 := by
  constructor
  · refine ⟨⟨by decide,by decide,by decide⟩,prime_two,by decide,?_⟩
    intro q hq hne hqd
    have hh := prime_two.2 q hqd
    have hqp := hq.1
    omega
  · intro hs
    have h1 : selected 5 1 := deep_forced (by decide) (by decide : 1 ≤ 1)
      (fun p hp _ => by have := hp.1; omega)
    have hcop := greedy_pairwise (selected_greedy 5) h1 hs (by decide)
    exact (by decide : ¬ Nat.Coprime (5-1) (5-3)) hcop

/-- The strict endpoint is never selected, and the shifted anchor
does not create an offset zero in the unanchored model. -/
theorem strict_boundary (n : Nat) :
    ¬ selected n n ∧ ¬ unanchoredSet n 0 := by
  constructor
  · intro hs
    have hh := ((selected_greedy n) n).mp hs
    omega
  · intro hs
    have hh := hs.1
    omega

private def primeTest (p : Nat) : Bool :=
  decide (1 < p) && (List.range (p+1)).all
    (fun d => decide (d ∣ p → d = 1 ∨ d = p))

private theorem primeTest_sound {p : Nat} (h : primeTest p = true) : Prime p := by
  unfold primeTest at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by have := h.1; omega : 0 < p) hd
  have hh := h.2 d (List.mem_range.mpr (by omega))
  exact hh hd

private theorem prime_three : Prime 3 := primeTest_sound (by decide)
private theorem prime_five : Prime 5 := primeTest_sound (by decide)
private theorem prime_seven : Prime 7 := primeTest_sound (by decide)
private theorem prime_thirteen : Prime 13 := primeTest_sound (by decide)
private theorem prime_nineteen : Prime 19 := primeTest_sound (by decide)
private theorem prime_173 : Prime 173 := primeTest_sound (by decide)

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

private theorem clean_five_1243 : CleanExcept 1243 (Candidate 1243) 5 8 := by
  refine ⟨⟨by decide,by decide,by decide⟩,prime_five,by decide,?_⟩
  intro q hq hne hqd a ha hlt _ hqa
  change q ∣ 5*(13*19) at hqd
  rcases prime_dvd_mul hq hqd with h5 | hh
  · exact hne (prime_eq_of_dvd hq prime_five h5)
  · rcases prime_dvd_mul hq hh with h13 | h19
    · have he := prime_eq_of_dvd hq prime_thirteen h13
      subst q
      exact no_large_predecessor (by decide : 8 < 1243) hlt (by decide) (by decide) hqa
    · have he := prime_eq_of_dvd hq prime_nineteen h19
      subst q
      exact no_large_predecessor (by decide : 8 < 1243) hlt (by decide) (by decide) hqa

private theorem clean_three_1243 : CleanExcept 1243 (Candidate 1243) 3 1 := by
  refine ⟨⟨by decide,by decide,by decide⟩,prime_three,by decide,?_⟩
  intro q _ _ _ a ha hlt
  omega

/-- Actual strict-prefix gain: the cofactor deadline of 5 at row 8
excludes the possible owner 18; row 32 is then forced. -/
theorem strict_prefix_gain_1243 :
    32*32 < 1243 ∧ ForcedFrom 1243 (Pruned 1243 (Candidate 1243)) 32 := by
  refine ⟨by decide,⟨⟨by decide,by decide,by decide⟩,?_⟩⟩
  intro p hp hpd a ha hlt hu hpa
  change p ∣ 7*173 at hpd
  rcases prime_dvd_mul hp hpd with h7 | h173
  · have he := prime_eq_of_dvd hp prime_seven h7
    subst p
    have hg := Nat.dvd_sub hpa (by decide : 7 ∣ 1243-32)
    rw [show 1243-a-(1243-32)=32-a by omega] at hg
    have hcases : a=4 ∨ a=11 ∨ a=18 ∨ a=25 := by omega
    rcases hcases with h4 | h11 | h18 | h25
    · subst a
      exact hu.2.2 3 prime_three (by decide) 1 (by decide) clean_three_1243
    · subst a
      exact (by decide : ¬Nat.Coprime (1243-11) 1243) hu.2.1.2.2
    · subst a
      exact hu.2.2 5 prime_five (by decide) 8 (by decide) clean_five_1243
    · subst a
      exact hu.2.2 3 prime_three (by decide) 1 (by decide) clean_three_1243
  · have he := prime_eq_of_dvd hp prime_173 h173
    subst p
    exact no_large_predecessor (by decide : 32 < 1243) hlt (by decide) (by decide) hpa

private theorem not_forced_of_hit {n d a p : Nat}
    (hp : Prime p) (hpd : p ∣ n-d) (hpa : p ∣ n-a)
    (ha : Candidate n a) (hlt : a < d) :
    ¬ ForcedFrom n (Candidate n) d := by
  intro hf
  exact hf.2 p hp hpd a ha.1 hlt ha hpa

private theorem ordinary_18_1243 : OrdinaryUpper 1243 (Candidate 1243) 18 := by
  refine ⟨⟨by decide,by decide,by decide⟩,?_⟩
  intro p hp hpd a hlt hf hpa
  change p ∣ 5*(5*(7*7)) at hpd
  have hcases : p=5 ∨ p=7 := by
    rcases prime_dvd_mul hp hpd with h5 | hh
    · exact Or.inl (prime_eq_of_dvd hp prime_five h5)
    · rcases prime_dvd_mul hp hh with h5 | h7
      · exact Or.inl (prime_eq_of_dvd hp prime_five h5)
      · rcases prime_dvd_mul hp h7 with h7 | h7
        · exact Or.inr (prime_eq_of_dvd hp prime_seven h7)
        · exact Or.inr (prime_eq_of_dvd hp prime_seven h7)
  have ha := hf.1.1
  rcases hcases with h5 | h7
  · subst p
    have hg := Nat.dvd_sub hpa (by decide : 5 ∣ 1243-18)
    rw [show 1243-a-(1243-18)=18-a by omega] at hg
    have hc : a=3 ∨ a=8 ∨ a=13 := by omega
    rcases hc with h3 | h8 | h13
    · subst a
      exact not_forced_of_hit prime_two (by decide : 2 ∣ 1243-3)
        (by decide : 2 ∣ 1243-1) ⟨by decide,by decide,by decide⟩ (by decide) hf
    · subst a
      exact not_forced_of_hit prime_five (by decide : 5 ∣ 1243-8)
        (by decide : 5 ∣ 1243-3) ⟨by decide,by decide,by decide⟩ (by decide) hf
    · subst a
      exact not_forced_of_hit prime_five (by decide : 5 ∣ 1243-13)
        (by decide : 5 ∣ 1243-3) ⟨by decide,by decide,by decide⟩ (by decide) hf
  · subst p
    have hg := Nat.dvd_sub hpa (by decide : 7 ∣ 1243-18)
    rw [show 1243-a-(1243-18)=18-a by omega] at hg
    have hc : a=4 ∨ a=11 := by omega
    rcases hc with h4 | h11
    · subst a
      exact not_forced_of_hit prime_three (by decide : 3 ∣ 1243-4)
        (by decide : 3 ∣ 1243-1) ⟨by decide,by decide,by decide⟩ (by decide) hf
    · subst a
      exact (by decide : ¬Nat.Coprime (1243-11) 1243) hf.1.2.2

/-- The same offset is genuinely missed by the ordinary second lower
round. No oracle or native computation is used. -/
theorem strict_dominance_1243 :
    ForcedFrom 1243 (Pruned 1243 (Candidate 1243)) 32 ∧
      ¬ ForcedFrom 1243 (OrdinaryUpper 1243 (Candidate 1243)) 32 := by
  refine ⟨strict_prefix_gain_1243.2,?_⟩
  intro hf
  exact hf.2 7 prime_seven (by decide) 18 (by decide) (by decide)
    ordinary_18_1243 (by decide)

theorem actual_selection_1243 : selected 1243 32 := by
  let tau := owner 1243 (selected 1243)
  have hl : Ledger 1243 tau :=
    schedule_to_ledger (greedy_to_schedule (selected_greedy 1243))
  have hf := forced_from_sound hl (pruned_sound hl (candidate_sound_upper hl))
    strict_prefix_gain_1243.2
  exact (greedy_iff_fresh (selected_greedy 1243) 32).mpr hf

#print axioms strict_prefix_gain_1243
#print axioms strict_dominance_1243
#print axioms actual_selection_1243

#print axioms clean_row_not_selected
#print axioms strict_boundary
end Erdos460.DeadlineControls
