import Init

/-! Earliest-owner obstruction, strict anchored offsets.
    The specification matches PR #46's core Greedy true predicate.
    This file certifies the arithmetic bridge from a finite residue
    certificate to actual earliest rejection. CRT existence and the
    unbounded harmonic progression estimate are written in the note. -/

namespace Erdos460EarliestOwner

def Greedy (n : Nat) (sel : Nat → Bool) : Prop :=
  ∀ a : Nat, sel a = true ↔
    1 ≤ a ∧ a < n ∧ Nat.Coprime (n-a) n ∧
    ∀ b : Nat, b < a → sel b = true → Nat.Coprime (n-a) (n-b)

/-- A positive owner, not the anchor, is the first actual blocker. -/
def FirstOwner (n : Nat) (sel : Nat → Bool) (q d : Nat) : Prop :=
  1 ≤ q ∧ q < d ∧ d < n ∧
  sel q = true ∧ sel d = false ∧ Nat.Coprime (n-d) n ∧
  ¬ Nat.Coprime (n-d) (n-q) ∧
  ∀ b : Nat, b < q → sel b = true → Nat.Coprime (n-d) (n-b)

/-- No prime assumption is needed for a common divisor bigger than one. -/
theorem not_coprime_of_common {p x y : Nat} (hp : 2 ≤ p)
    (hx : p ∣ x) (hy : p ∣ y) : ¬ Nat.Coprime x y := by
  intro hc
  have hd := Nat.dvd_gcd hx hy
  rw [hc] at hd
  have hh := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

/-- A gap bound excludes every nontrivial common divisor with offset 1. -/
theorem clear_first {n D d : Nat} (hd : 1 < d) (hdn : d < n)
    (hD : d ≤ D)
    (hclear : ∀ r : Nat, 2 ≤ r → r ≤ D → ¬ r ∣ n-1) :
    Nat.Coprime (n-d) (n-1) := by
  unfold Nat.Coprime
  apply Classical.byContradiction
  intro hne
  let r := Nat.gcd (n-d) (n-1)
  have hleft : r ∣ n-d := Nat.gcd_dvd_left _ _
  have hright : r ∣ n-1 := Nat.gcd_dvd_right _ _
  have hpos : 0 < r := by
    apply Classical.byContradiction
    intro h
    have hz : r = 0 := by omega
    rw [hz] at hleft
    have := Nat.eq_zero_of_zero_dvd hleft
    omega
  have htwo : 2 ≤ r := by change r ≠ 1 at hne; omega
  have hgap : r ∣ d-1 := by
    have hh := Nat.dvd_sub hright hleft
    rwa [show (n-1)-(n-d) = d-1 by omega] at hh
  have hle := Nat.le_of_dvd (by omega : 0 < d-1) hgap
  exact hclear r htwo (by omega) hright

/-- All selected offsets before q are confined to 1. -/
theorem earlier_eq_one {n q : Nat} {sel : Nat → Bool}
    (h : Greedy n sel)
    (hsmall : ∀ b : Nat, 2 ≤ b → b < q → ¬ Nat.Coprime (n-b) n)
    {b : Nat} (hb : b < q) (hs : sel b = true) : b = 1 := by
  have he := (h b).mp hs
  apply Classical.byContradiction
  intro hn
  exact hsmall b (by omega : 2 ≤ b) hb he.2.2.1

/-- The residue certificate forces q to be accepted and makes it the
    earliest actual positive owner for every later eligible collision. -/
theorem first_owner_of_clear_prefix {n q D p d : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (hq : 2 ≤ q) (hqd : q < d)
    (hdD : d ≤ D) (hdn : d < n) (hp : 2 ≤ p)
    (hsmall : ∀ b : Nat, 2 ≤ b → b < q → ¬ Nat.Coprime (n-b) n)
    (hqanchor : Nat.Coprime (n-q) n)
    (hdanchor : Nat.Coprime (n-d) n)
    (hclear : ∀ r : Nat, 2 ≤ r → r ≤ D → ¬ r ∣ n-1)
    (hpq : p ∣ n-q) (hpd : p ∣ n-d) :
    FirstOwner n sel q d := by
  have hqsel : sel q = true := by
    apply (h q).mpr
    refine ⟨by omega, by omega, hqanchor, ?_⟩
    intro b hb hs
    rw [earlier_eq_one h hsmall hb hs]
    exact clear_first (by omega) (by omega) (by omega : q ≤ D) hclear
  have hcollision := not_coprime_of_common hp hpd hpq
  have hds : sel d = false := by
    cases he : sel d with
    | false => rfl
    | true =>
      exact False.elim (hcollision (((h d).mp he).2.2.2 q hqd hqsel))
  refine ⟨by omega, hqd, hdn, hqsel, hds, hdanchor, hcollision, ?_⟩
  intro b hb hs
  rw [earlier_eq_one h hsmall hb hs]
  exact clear_first (by omega) hdn hdD hclear

/-- A common divisor at q propagates to every offset q+j*M
    when p divides the stride. -/
theorem progression_collision {n q p M j : Nat}
    (_hd : q+j*M < n) (hpq : p ∣ n-q) (hpM : p ∣ M) :
    p ∣ n-(q+j*M) := by
  have hj : p ∣ j*M := Nat.dvd_mul_left_of_dvd hpM j
  have hh := Nat.dvd_sub hpq hj
  rwa [show (n-q)-j*M = n-(q+j*M) by omega] at hh

/-- Exact structural bridge for an entire finite progression. -/
theorem first_owner_progression {n q D p M K : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (hq : 2 ≤ q) (hM : 0 < M)
    (hD : q+K*M ≤ D) (hDn : D < n) (hp : 2 ≤ p)
    (hsmall : ∀ b : Nat, 2 ≤ b → b < q → ¬ Nat.Coprime (n-b) n)
    (hqanchor : Nat.Coprime (n-q) n)
    (hanchor : ∀ j : Nat, 1 ≤ j → j ≤ K → Nat.Coprime (n-(q+j*M)) n)
    (hclear : ∀ r : Nat, 2 ≤ r → r ≤ D → ¬ r ∣ n-1)
    (hpq : p ∣ n-q) (hpM : p ∣ M) :
    ∀ j : Nat, 1 ≤ j → j ≤ K → FirstOwner n sel q (q+j*M) := by
  intro j hj hjK
  have hm : j*M ≤ K*M := Nat.mul_le_mul_right M hjK
  have hpos : 0 < j*M := Nat.mul_pos (by omega) hM
  have hd : q+j*M < n := by omega
  exact first_owner_of_clear_prefix h hq (by omega) (by omega) hd hp hsmall
    hqanchor (hanchor j hj hjK) hclear hpq
    (progression_collision hd hpq hpM)

#print axioms not_coprime_of_common
#print axioms clear_first
#print axioms earlier_eq_one
#print axioms first_owner_of_clear_prefix
#print axioms progression_collision
#print axioms first_owner_progression
end Erdos460EarliestOwner
