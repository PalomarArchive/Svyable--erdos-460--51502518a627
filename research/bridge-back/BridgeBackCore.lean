/-
Erdős #460 — leap across the bridge, build it back: abstract core.
Core-only Lean (no Mathlib). Masses are Nat-scaled (multiply rational
masses by a common denominator); every theorem is pure order/addition
bookkeeping, so the analytic content stays exactly where the note
labels it: in the hypotheses APR / MiddleBound, which are NOT proved
here. Clone inherits the plan, never the status.
-/

namespace BridgeBack460

/-- Negative leap composition: prefix + middle + tail bounds give a
total bound. This is the exact shape a bounded-middle primorial
sequence would feed (prefix weight 1, tail O(1) by PR #43 written). -/
theorem total_le_of_parts {p m t cp cm ct : Nat}
    (hp : p ≤ cp) (hm : m ≤ cm) (ht : t ≤ ct) :
    p + m + t ≤ cp + cm + ct := by omega

/-- APR leap, one block: if total prime mass splits as accepted +
blocked, blocked mass is charged to active primes with total charge
S, and APR says S + eps ≤ total, then accepted mass ≥ eps. -/
theorem accepted_ge_of_apr {total accepted blocked charge eps : Nat}
    (hsplit : total = accepted + blocked)
    (hcharge : blocked ≤ charge)
    (hapr : charge + eps ≤ total) :
    eps ≤ accepted := by omega

/-- Contrapositive face of APR (necessary condition for suppression):
if accepted mass is below eps, the active-prime charge must cover
all but eps of the total mass. A bounded-middle construction must
therefore buy near-total active coverage in every block it suppresses. -/
theorem charge_covers_of_suppressed {total accepted blocked charge eps : Nat}
    (hsplit : total = accepted + blocked)
    (hcharge : blocked ≤ charge)
    (hsupp : accepted < eps) :
    total < charge + eps := by omega

/-- Sum of a list of Nat masses. -/
def massSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + massSum xs

theorem massSum_append (xs ys : List Nat) :
    massSum (xs ++ ys) = massSum xs + massSum ys := by
  induction xs with
  | nil => simp [massSum]
  | cons x xs ih => simp [massSum, ih, Nat.add_assoc]

/-- Iterated APR: if each of J blocks accepts mass ≥ eps, the blocks
together accept ≥ J * eps. One block of APR is not divergence;
J → ∞ blocks at fixed eps is. This is the quantifier the positive
route must actually earn. -/
theorem blocks_ge (eps : Nat) : ∀ blocks : List Nat,
    (∀ b ∈ blocks, eps ≤ b) → blocks.length * eps ≤ massSum blocks
  | [], _ => by simp [massSum]
  | b :: bs, h => by
      have hb : eps ≤ b := h b (by simp)
      have hbs : bs.length * eps ≤ massSum bs :=
        blocks_ge eps bs (fun x hx => h x (List.mem_cons_of_mem b hx))
      simp [massSum, Nat.succ_mul]
      omega

/-- The two leaps collide: a middle bound C and J blocks each
accepting ≥ eps > 0 are incompatible once J * eps > C. So exactly
one of {iterated APR with J unbounded, bounded middle} can hold;
the missing lemma is whichever side fails. -/
theorem middle_bound_excludes_many_blocks {C eps : Nat} (blocks : List Nat)
    (hmiddle : massSum blocks ≤ C)
    (hblocks : ∀ b ∈ blocks, eps ≤ b)
    (hJ : C < blocks.length * eps) : False := by
  have h := blocks_ge eps blocks hblocks
  omega

/-- Owner-cover charging, abstract form: if the blocked items form a
sublist of the charged items (each blocked prime assigned a distinct
slot in the active-prime charge list, overlaps counted with
multiplicity on the charge side), blocked mass ≤ charge mass. -/
theorem massSum_le_of_sublist {xs ys : List Nat} (h : List.Sublist xs ys) :
    massSum xs ≤ massSum ys := by
  induction h with
  | slnil => simp [massSum]
  | cons a _ ih => simp [massSum]; omega
  | cons_cons a _ ih => simp [massSum]; omega

/-- Density ≠ pointwise, abstract warning (the #1201 lesson):
the sequence f(2k)=0, f(2k+1)=2 has pair-average exactly 1 at every
scale, yet hits 0 infinitely often. An averaged APR therefore cannot
by itself exclude a sparse bounded subsequence; the pointwise
quantifier must be earned separately. -/
def altSeq (n : Nat) : Nat := 2 * (n % 2)

theorem altSeq_even (k : Nat) : altSeq (2 * k) = 0 := by
  simp [altSeq, Nat.mul_mod_right]

theorem altSeq_pair (k : Nat) :
    altSeq (2 * k) + altSeq (2 * k + 1) = 2 := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  simp [altSeq, h1, Nat.mul_mod_right]

/-- Anchored-owner statistic, abstract form (Sidon clone plan):
charging blocked mass to owners is location-sensitive iff two
configurations with the same total charge can have different
owner-weighted charge. Here: same multiset of charges, different
anchor weights, different weighted sums — the finite shadow of
"lag counts do not determine J(A,S,W)". -/
def weightedSum : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, x :: xs => w * x + weightedSum ws xs

theorem owner_location_matters :
    weightedSum [1, 0] [3, 5] ≠ weightedSum [1, 0] [5, 3] := by
  decide

/-- Controls: positive, falsifier, boundary. -/
example : 1 + 5 + 2 ≤ 1 + 5 + 2 := total_le_of_parts (p := 1) (m := 5) (t := 2) (by decide) (by decide) (by decide)
example : ¬ ((10 : Nat) < 3 + 2) := by decide  -- APR with eps=2, charge=3, total=10 forces accepted ≥ 7, not suppressed
example : massSum [2, 2, 2] = 6 := by decide
example : (3 : Nat) * 2 ≤ massSum [2, 3, 4] := blocks_ge 2 [2, 3, 4] (by decide)
example : altSeq 100 = 0 ∧ altSeq 101 = 2 := by decide

#print axioms total_le_of_parts
#print axioms accepted_ge_of_apr
#print axioms charge_covers_of_suppressed
#print axioms blocks_ge
#print axioms middle_bound_excludes_many_blocks
#print axioms massSum_le_of_sublist
#print axioms altSeq_pair
#print axioms owner_location_matters

end BridgeBack460
