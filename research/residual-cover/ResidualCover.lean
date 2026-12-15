import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ResidualCover

abbrev Rows := List (List Nat)
abbrev PrimeSet := Nat → Prop

def covers (R : Rows) (S : PrimeSet) : Prop :=
  ∀ e ∈ R, ∃ p ∈ e, S p

def forced (R : Rows) (p : Nat) : Prop := [p] ∈ R

def baseline (R : Rows) (free : PrimeSet) (p : Nat) : Prop :=
  forced R p ∨ free p

def avoids (e : List Nat) (S : PrimeSet) : Prop := ∀ p ∈ e, ¬ S p

def coversResidual (R : Rows) (S T : PrimeSet) : Prop :=
  ∀ e ∈ R, avoids e S → ∃ p ∈ e, T p

theorem forced_in_every_cover {R : Rows} {S : PrimeSet} (h : covers R S) :
    ∀ p, forced R p → S p := by
  intro p hp
  obtain ⟨q, hq, qs⟩ := h [p] hp
  have he : q = p := by simpa using hq
  exact he ▸ qs

/-- Singleton witnesses characterize individually mandatory prime variables in
the unrestricted monotone cover problem. This does not characterize optima. -/
theorem forced_iff_mandatory {R : Rows} (hne : ∀ e ∈ R, e ≠ []) (p : Nat)
    (hnd : ∀ e ∈ R, e.Nodup) :
    forced R p ↔ ∀ S : PrimeSet, covers R S → S p := by
  constructor
  · intro hp S hc
    exact forced_in_every_cover hc p hp
  · intro hm
    apply Classical.byContradiction
    intro hsingle
    have hcover : covers R (fun q => q ≠ p) := by
      intro e he
      cases e with
      | nil => exact False.elim (hne [] he rfl)
      | cons a l =>
        by_cases ha : a = p
        · subst a
          cases l with
          | nil => exact False.elim (hsingle he)
          | cons b bs =>
            have hb : b ≠ p := by
              intro eq
              subst b
              simpa using hnd (p :: p :: bs) he
            exact ⟨b, by simp, hb⟩
        · exact ⟨a, by simp, ha⟩
    exact hm _ hcover rfl

/-- Transfer across the quotient: baseline-hit rows disappear; only the rows
disjoint from the baseline constrain the added primes. -/
theorem union_cover_iff_residual (R : Rows) (S T : PrimeSet) :
    covers R (fun p => S p ∨ T p) ↔ coversResidual R S T := by
  constructor
  · intro h e he hn
    obtain ⟨p, pe, hp⟩ := h e he
    exact ⟨p, pe, hp.resolve_left (hn p pe)⟩
  · intro h e he
    by_cases ha : avoids e S
    · obtain ⟨p, pe, hp⟩ := h e he ha
      exact ⟨p, pe, Or.inr hp⟩
    · apply Classical.byContradiction
      intro hn
      apply ha
      intro p pe ps
      exact hn ⟨p, pe, Or.inl ps⟩

/-- If no residual rows survive, forced and free primes minimize every monotone
cost invariant under adding free primes. Integer costs include scaled rationals. -/
theorem no_residual_optimal (R : Rows) (free : PrimeSet) (cost : PrimeSet → Int)
    (hno : ∀ e ∈ R, ¬ avoids e (baseline R free))
    (hmono : ∀ S T : PrimeSet, (∀ p, S p → T p) → cost S ≤ cost T)
    (hfree : ∀ S : PrimeSet, cost (fun p => S p ∨ free p) = cost S) :
    covers R (baseline R free) ∧
      ∀ S, covers R S → cost (baseline R free) ≤ cost S := by
  constructor
  · intro e he
    apply Classical.byContradiction
    intro hn
    exact hno e he (fun p pe hp => hn ⟨p, pe, hp⟩)
  · intro S hs
    rw [← hfree S]
    exact hmono _ _ (fun p hp => hp.imp_left (forced_in_every_cover hs p))

#print axioms forced_in_every_cover
#print axioms forced_iff_mandatory
#print axioms union_cover_iff_residual
#print axioms no_residual_optimal
end Erdos460.ResidualCover
