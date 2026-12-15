/-
Erdős #460 — inverse induction pyramid, owner-location core.

Sven, 2026-12-11 22:28 CST: "pyramid proof", "inverse induction",
"prove it".

What is proved here (PURE, core-only Lean 4.36.0, no Mathlib):
the exact finite bookkeeping theorem that an apex bound propagates
down a pyramid of owner layers.  Each layer carries owners; each
owner has a location, a selected weight (scaled reciprocal mass),
a budget, and a prime charge.  The owner's excess is the part of
its charge above budget -- in #460 language, multiple prime
ownership plus delayed prime acquisition, priced exactly.

Exact theorem (`pyramid_bound`): if every layer's total prime
charge is at least `eps`, and every owner's budget is at most
`T` times its selected weight, then

    height * eps <= T * totalWeight + totalExcess.

Inverse-induction corollary (`apex_bound_bounds_height`): if the
apex bounds total selected weight by `C` and total excess by `E`,
then `height * eps <= T * C + E`.  So a pyramid of unbounded
height with a fixed per-layer prime-mass floor forces selected
weight or excess to grow.  That dichotomy is the whole content;
it is also exactly the #460 transfer wall.

What is NOT proved here: that #460's layers satisfy the per-layer
charge floor with a useful `eps`, or that excess is small.  Those
are the open analytic inputs (prime mass Theta(log Y) is written,
PR #43; the excess lemma sum (H_a - sqrt(log Y)/a)_+ = o(log Y)
is OPEN).  Masses are Nat-scaled by a common denominator; the
rational statement is recovered by dividing through.  Clone
inherits the plan, never the status.  No resolution claimed.
-/

namespace InversePyramid460

/-- One owner: a selected offset, abstractly.  `loc` is its
location (anchor weight), `weight` its scaled selected mass
(scaled `1/a`), `budget` its scaled allowance (`T/a` at scale),
`charge` its scaled assigned prime mass (`H_a` at scale). -/
structure Owner where
  loc : Nat
  weight : Nat
  budget : Nat
  charge : Nat
deriving DecidableEq, Repr

/-- Excess: charge above budget.  Truncated subtraction is exact
here because the charge lemma below re-adds the budget. -/
def Owner.excess (o : Owner) : Nat := o.charge - o.budget

/-- Location-weighted charge: where the owner sits matters. -/
def Owner.locatedCharge (o : Owner) : Nat := o.loc * o.charge

/-- Sum of a Nat-valued statistic over a list of owners. -/
def sumBy (f : Owner → Nat) : List Owner → Nat
  | [] => 0
  | o :: os => f o + sumBy f os

theorem sumBy_le {f g : Owner → Nat} (os : List Owner)
    (h : ∀ o ∈ os, f o ≤ g o) : sumBy f os ≤ sumBy g os := by
  induction os with
  | nil => simp [sumBy]
  | cons o os ih =>
      have ho : f o ≤ g o := h o (by simp)
      have hos : sumBy f os ≤ sumBy g os :=
        ih (fun x hx => h x (List.mem_cons_of_mem o hx))
      simp [sumBy]
      omega

theorem sumBy_add (f g : Owner → Nat) (os : List Owner) :
    sumBy (fun o => f o + g o) os = sumBy f os + sumBy g os := by
  induction os with
  | nil => simp [sumBy]
  | cons o os ih => simp [sumBy, ih]; omega

theorem sumBy_mul_left (T : Nat) (f : Owner → Nat) (os : List Owner) :
    sumBy (fun o => T * f o) os = T * sumBy f os := by
  induction os with
  | nil => simp [sumBy]
  | cons o os ih => simp [sumBy, ih, Nat.mul_add]

/-- Per-owner charge split: charge is budget plus excess, with no
loss.  This is the finite identity behind
`sum H_a <= T * M + sum (H_a - T/a)_+`. -/
theorem owner_charge_le (o : Owner) :
    o.charge ≤ o.budget + o.excess := by
  simp [Owner.excess]
  omega

/-- Layer lemma: total prime charge of one layer is at most
`T` times total selected weight plus total excess, provided every
owner's budget is within `T` times its weight. -/
theorem layer_charge_le {T : Nat} (os : List Owner)
    (hbudget : ∀ o ∈ os, o.budget ≤ T * o.weight) :
    sumBy Owner.charge os ≤
      T * sumBy Owner.weight os + sumBy Owner.excess os := by
  have h1 : sumBy Owner.charge os ≤
      sumBy (fun o => o.budget + o.excess) os :=
    sumBy_le os (fun o _ => owner_charge_le o)
  have h2 : sumBy Owner.budget os ≤ T * sumBy Owner.weight os := by
    have := sumBy_le os hbudget
    rwa [sumBy_mul_left] at this
  rw [sumBy_add] at h1
  omega

/-- A pyramid, built from the apex down: each layer is a list of
owners sitting on the pyramid below it.  Induction on this type
is inverse induction: assume the bound at the apex, descend. -/
inductive Pyramid where
  | apex : Pyramid
  | layer : List Owner → Pyramid → Pyramid

def Pyramid.height : Pyramid → Nat
  | .apex => 0
  | .layer _ rest => rest.height + 1

def Pyramid.weight : Pyramid → Nat
  | .apex => 0
  | .layer os rest => sumBy Owner.weight os + rest.weight

def Pyramid.excess : Pyramid → Nat
  | .apex => 0
  | .layer os rest => sumBy Owner.excess os + rest.excess

def Pyramid.charge : Pyramid → Nat
  | .apex => 0
  | .layer os rest => sumBy Owner.charge os + rest.charge

/-- Layer hypotheses: every layer carries prime charge at least
`eps`, and every owner's budget is within `T` times its weight.
In #460 these are the analytic inputs, named, not proved. -/
def LayersOK (eps T : Nat) : Pyramid → Prop
  | .apex => True
  | .layer os rest =>
      eps ≤ sumBy Owner.charge os ∧
      (∀ o ∈ os, o.budget ≤ T * o.weight) ∧
      LayersOK eps T rest

/-- **Pyramid bound (inverse induction).**  A pyramid whose every
layer carries prime charge `>= eps`, with owner budgets within
`T` times selected weight, satisfies

    height * eps <= T * weight + excess.

Proof is induction from the apex down: the layer lemma prices the
top layer, the induction hypothesis prices everything below. -/
theorem pyramid_bound {eps T : Nat} :
    ∀ p : Pyramid, LayersOK eps T p →
      p.height * eps ≤ T * p.weight + p.excess
  | .apex, _ => by simp [Pyramid.height, Pyramid.weight, Pyramid.excess]
  | .layer os rest, h => by
      obtain ⟨hfloor, hbudget, hrest⟩ := h
      have hlayer := layer_charge_le os hbudget
      have ih := pyramid_bound rest hrest
      simp only [Pyramid.height, Pyramid.weight, Pyramid.excess]
      rw [Nat.add_mul, Nat.mul_add]
      omega

/-- **Apex bound bounds height.**  If total selected weight is at
most `C` and total excess at most `E`, the pyramid cannot be
taller than the apex budget allows: `height * eps <= T * C + E`.
Bounded middle plus bounded excess plus a per-layer prime floor
is a finite pyramid.  Unbounded height forces weight or excess
to grow -- there is no fourth escape. -/
theorem apex_bound_bounds_height {eps T C E : Nat} {p : Pyramid}
    (hok : LayersOK eps T p)
    (hweight : p.weight ≤ C) (hexcess : p.excess ≤ E) :
    p.height * eps ≤ T * C + E := by
  have h := pyramid_bound p hok
  have hmul : T * p.weight ≤ T * C := Nat.mul_le_mul_left T hweight
  omega

/-- Height itself is bounded when the per-layer floor is positive. -/
theorem height_le_of_apex_bound {eps T C E : Nat} {p : Pyramid}
    (hok : LayersOK eps T p) (heps : 1 ≤ eps)
    (hweight : p.weight ≤ C) (hexcess : p.excess ≤ E) :
    p.height ≤ T * C + E := by
  have h := apex_bound_bounds_height hok hweight hexcess
  have hle : p.height * 1 ≤ p.height * eps :=
    Nat.mul_le_mul_left p.height heps
  omega

/-- **Dichotomy, exact.**  If the pyramid is taller than the apex
budget `T * C + E` pays for at floor `eps`, then selected weight
exceeds `C` or excess exceeds `E`.  In #460: either the middle
sum grows, or multiple/delayed ownership excess grows. -/
theorem weight_or_excess_grows {eps T C E : Nat} {p : Pyramid}
    (hok : LayersOK eps T p)
    (htall : T * C + E < p.height * eps) :
    C < p.weight ∨ E < p.excess := by
  by_cases hw : p.weight ≤ C
  · right
    by_cases he : E < p.excess
    · exact he
    · exfalso
      have hle : p.excess ≤ E := by omega
      have := apex_bound_bounds_height hok hw hle
      omega
  · left
    omega

/-- Excess is forced, quantitatively: tall pyramid, bounded
weight, then excess alone must pay the difference. -/
theorem excess_forced {eps T C : Nat} {p : Pyramid}
    (hok : LayersOK eps T p) (hweight : p.weight ≤ C) :
    p.height * eps ≤ T * C + p.excess := by
  have h := pyramid_bound p hok
  have hmul : T * p.weight ≤ T * C := Nat.mul_le_mul_left T hweight
  omega

/-- Owner location matters: same charge multiset, same total
charge, different locations, different located charge.  The
finite shadow of anchored statistics not being determined by
unlocated totals (Sidon `J(A,S,W)` vs lag counts; #460 owner
charge vs total prime mass). -/
theorem owner_location_matters :
    sumBy Owner.locatedCharge
        [⟨1, 0, 0, 3⟩, ⟨0, 0, 0, 5⟩] ≠
      sumBy Owner.locatedCharge
        [⟨1, 0, 0, 5⟩, ⟨0, 0, 0, 3⟩] ∧
    sumBy Owner.charge [⟨1, 0, 0, 3⟩, ⟨0, 0, 0, 5⟩] =
      sumBy Owner.charge [⟨1, 0, 0, 5⟩, ⟨0, 0, 0, 3⟩] := by
  decide

/- Controls: positive, falsifier, boundary. -/

-- Positive: two layers, floor eps = 2, T = 1, weight 2, excess 2.
example :
    LayersOK 2 1
      (.layer [⟨0, 1, 1, 2⟩] (.layer [⟨0, 1, 1, 2⟩] .apex)) := by
  refine ⟨by decide, ?_, by decide, ?_, trivial⟩ <;> decide

example :
    (Pyramid.layer [⟨0, 1, 1, 2⟩]
      (.layer [⟨0, 1, 1, 2⟩] .apex)).height * 2 ≤
    1 * (Pyramid.layer [⟨0, 1, 1, 2⟩]
      (.layer [⟨0, 1, 1, 2⟩] .apex)).weight +
    (Pyramid.layer [⟨0, 1, 1, 2⟩]
      (.layer [⟨0, 1, 1, 2⟩] .apex)).excess := by decide

-- Falsifier, excess cannot be dropped: one owner, weight 1,
-- budget 1, charge 2, floor eps = 2, T = 1.  Height * eps = 2
-- exceeds T * weight = 1; excess = 1 exactly pays the gap.
example :
    ¬ ((Pyramid.layer [⟨0, 1, 1, 2⟩] .apex).height * 2 ≤
       1 * (Pyramid.layer [⟨0, 1, 1, 2⟩] .apex).weight) := by decide

-- Falsifier, budget hypothesis cannot be dropped: weight 0,
-- budget 10, charge 10, excess 0, floor eps = 10, T = 1.
-- LayersOK fails exactly at the budget clause.
example :
    ¬ LayersOK 10 1 (.layer [⟨0, 0, 10, 10⟩] .apex) := by
  intro h
  exact absurd (h.2.1 ⟨0, 0, 10, 10⟩ (by simp)) (by decide)

-- Boundary: apex alone, and eps = 0 is vacuous at any height.
example : Pyramid.apex.height * 5 ≤ 3 * Pyramid.apex.weight +
    Pyramid.apex.excess := by decide

example (p : Pyramid) (h : LayersOK 0 1 p) :
    p.height * 0 ≤ 1 * p.weight + p.excess :=
  pyramid_bound p h

-- #460 falsifier controls (computational inputs, PR #43 / Astra
-- trace, NOT proved here): constant-one transfer is false.
-- Y = 13: owner a = 29, prime p = 19, H_a = 1/19 > 1/29 = budget
-- at T = 1; cross-multiplied, 29 <= 19 is false.
example : ¬ ((29 : Nat) ≤ 19) := by decide

-- Y = 37: mandatory prime mass >= 1.105628784363 exceeds middle
-- sum M(37) <= 1.103642102778.  Scaled by 10^12, T = 1, E = 0
-- transfer fails by 1986681585 scaled units.
example : ¬ ((1105628784363 : Nat) ≤ 1103642102778) := by omega

example :
    (1105628784363 : Nat) - 1103642102778 = 1986681585 := by omega

#print axioms owner_charge_le
#print axioms layer_charge_le
#print axioms pyramid_bound
#print axioms apex_bound_bounds_height
#print axioms height_le_of_apex_bound
#print axioms weight_or_excess_grows
#print axioms excess_forced
#print axioms owner_location_matters

end InversePyramid460
