import Init
import Lean.Elab.Tactic.Omega

/-!
Exact overlap credit for finite #460 owner budgets. Weights are integers
scaled by one common denominator. Each target should occur once in an
application to a finite set of offsets. A group can stand for several
owners; its hit predicate is the union of their legal hits.
-/

namespace Erdos460.OwnerOverlap

def mass (weight : Nat → Nat) (hit : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: as => (if hit a then weight a else 0) + mass weight hit as

def anyHit (hit : Nat → Nat → Bool) (groups : List Nat) (a : Nat) : Bool :=
  groups.any (fun g => hit g a)

def raw (weight : Nat → Nat) (hit : Nat → Nat → Bool) (targets : List Nat) :
    List Nat → Nat
  | [] => 0
  | g :: gs => mass weight (hit g) targets + raw weight hit targets gs

def overlap (weight : Nat → Nat) (hit : Nat → Nat → Bool) (targets : List Nat) :
    List Nat → Nat
  | [] => 0
  | g :: gs =>
      mass weight (fun a => hit g a && anyHit hit gs a) targets +
        overlap weight hit targets gs

theorem mass_or_add_and (weight : Nat → Nat) (p q : Nat → Bool)
    (targets : List Nat) :
    mass weight (fun a => p a || q a) targets +
      mass weight (fun a => p a && q a) targets =
      mass weight p targets + mass weight q targets := by
  induction targets with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp only [mass, hp, hq, Bool.false_or, Bool.true_or, Bool.false_and,
        Bool.true_and, Bool.false_eq_true, ite_false, ite_true] at ⊢ <;> omega

theorem covered_add_uncovered (weight : Nat → Nat) (p : Nat → Bool)
    (targets : List Nat) :
    mass weight p targets + mass weight (fun a => !(p a)) targets =
      mass weight (fun _ => true) targets := by
  induction targets with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [mass, hp] <;> omega

/-- Every extra occurrence above the first is paid exactly once by overlap
with the union of the later groups. No assignment of targets is needed. -/
theorem raw_eq_cover_add_overlap (weight : Nat → Nat) (hit : Nat → Nat → Bool)
    (targets groups : List Nat) :
    raw weight hit targets groups =
      mass weight (anyHit hit groups) targets + overlap weight hit targets groups := by
  induction groups with
  | nil =>
    have h (ts : List Nat) : mass weight (anyHit hit []) ts = 0 := by
      induction ts with
      | nil => rfl
      | cons a as ih => simp [mass, anyHit, ih]
    simp [raw, overlap, h]
  | cons g gs ih =>
    have h := mass_or_add_and weight (hit g) (anyHit hit gs) targets
    change mass weight (hit g) targets + raw weight hit targets gs =
      mass weight (fun a => hit g a || anyHit hit gs a) targets +
        (mass weight (fun a => hit g a && anyHit hit gs a) targets +
          overlap weight hit targets gs)
    omega

theorem mass_le_of_hit_subset (weight : Nat → Nat) (p q : Nat → Bool)
    (targets : List Nat) (h : ∀ a ∈ targets, p a = true → q a = true) :
    mass weight p targets ≤ mass weight q targets := by
  induction targets with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp [mass, hp, hq] <;> omega
    | true =>
      have hq := h a (by simp) hp
      simp [mass, hp, hq]
      omega

/-- Credit for overlaps can make an otherwise useless raw cover estimate
force positive accepted weight. 'rejected' must have a legal group hit. -/
theorem accepted_ge_of_overlap_credit
    (weight : Nat → Nat) (hit : Nat → Nat → Bool) (rejected : Nat → Bool)
    (targets groups : List Nat) (budget credit floor : Nat)
    (hcover : ∀ a ∈ targets, rejected a = true → anyHit hit groups a = true)
    (hbudget : raw weight hit targets groups ≤ budget)
    (hcredit : credit ≤ overlap weight hit targets groups)
    (hroom : budget + floor ≤ mass weight (fun _ => true) targets + credit) :
    floor ≤ mass weight (fun a => !(rejected a)) targets := by
  have hc := mass_le_of_hit_subset weight rejected (anyHit hit groups) targets hcover
  have hr := raw_eq_cover_add_overlap weight hit targets groups
  have hp := covered_add_uncovered weight rejected targets
  omega

/-- A positive owner can block only a later offset. Targets in an
application are anchor-eligible offsets below n. -/
def ownerHit (n b a : Nat) : Bool :=
  decide (b < a) && !(Nat.gcd (n - b) (n - a) == 1)

/-- Specialization to real chronological gcd hits. The greedy input is
the rejection witness for each target; no hypothesis bounds a single
owner's charge by a multiple of that owner's own weight. -/
theorem accepted_ge_of_greedy_owner_overlap
    (n : Nat) (weight : Nat → Nat) (accepted : Nat → Bool)
    (targets owners : List Nat) (budget credit floor : Nat)
    (hgreedy : ∀ a ∈ targets, accepted a = false →
      ∃ b ∈ owners, b < a ∧ Nat.gcd (n - b) (n - a) ≠ 1)
    (hbudget : raw weight (ownerHit n) targets owners ≤ budget)
    (hcredit : credit ≤ overlap weight (ownerHit n) targets owners)
    (hroom : budget + floor ≤ mass weight (fun _ => true) targets + credit) :
    floor ≤ mass weight accepted targets := by
  have hc : ∀ a ∈ targets, (!accepted a) = true → anyHit (ownerHit n) owners a = true := by
    intro a ha hr
    have hh : accepted a = false := by
      cases e : accepted a <;> simp_all
    obtain ⟨b, hb, ht, hg⟩ := hgreedy a ha hh
    exact List.any_eq_true.mpr ⟨b, hb, by simp [ownerHit, ht, hg]⟩
  have h := accepted_ge_of_overlap_credit weight (ownerHit n)
    (fun a => !accepted a) targets owners budget credit floor hc hbudget hcredit hroom
  simpa only [Bool.not_not] using h

example : ownerHit 10 1 4 = true := by decide
example : ownerHit 10 4 1 = false := by decide

private def sampleHit (_g a : Nat) : Bool := a == 2
private def sampleWeight (a : Nat) : Nat := if a == 2 then 7 else 3

-- Two groups hit the same weight-7 target. Raw cost 14 exceeds total
-- weight 10, but overlap credit 7 recovers the true uncovered weight 3.
example : 3 ≤ mass sampleWeight (fun a => !(a == 2)) [2,3] := by
  apply accepted_ge_of_overlap_credit sampleWeight sampleHit (fun a => a == 2)
    [2,3] [10,11] 14 7 3
  · intro a _ ha
    simpa [anyHit, sampleHit] using ha
  · decide
  · decide
  · decide

example : raw sampleWeight sampleHit [2,3] [10,11] = 14 := by decide
example : overlap sampleWeight sampleHit [2,3] [10,11] = 7 := by decide
example : mass sampleWeight (anyHit sampleHit []) [2,3] = 0 := by decide
example : overlap sampleWeight sampleHit [] [10,11] = 0 := by decide

#print axioms mass_or_add_and
#print axioms covered_add_uncovered
#print axioms raw_eq_cover_add_overlap
#print axioms mass_le_of_hit_subset
#print axioms accepted_ge_of_overlap_credit
#print axioms accepted_ge_of_greedy_owner_overlap

end Erdos460.OwnerOverlap
