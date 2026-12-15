# Exact weighted owner cuts and the scalar-budget barrier

## Status and scope

Finite Lean theorems, genuine-history falsifier, and an explicit remaining
arithmetic implication. This does not prove full divergence of the strict
anchored reciprocal sum and does not construct a bounded full-cost subsequence.

The branch starts from main at
845af1dce4134112504e8f0458cb1a33a0131ea5.
Lean is pinned to 4.36.0 and Mathlib to
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The existing definition-zero model
research/AcquisitionFixedPoint.lean is unchanged, blob
8f72fe48981c6466fd41659726ad9fea33f56ea1.
No import of Challenge.lean or its open proof holes occurs.

The weighted Hall theorem is a formalization of a classical finite matching
mechanism, not a new arithmetic theorem or a priority claim. Its value here
is a sufficient as well as necessary certificate, an exact transport to the
actual chronological graph, and a falsifier of common cut shortcuts.

## 1. Exact anchored model

Offset 0 is selected. For n>=2, scan a=1,...,n-1. Select a precisely when
gcd(n-a,n-b)=1 for every earlier selected b, including 0.
Only positive selected offsets contribute 1/a. Let S(n) be that complete
strict sum.

The imported acquisition ledger is proved equivalent to this rule.
A prime p has one acquisition offset tau(p), with anchor ownership at zero.
The sentinel n means it is not acquired in the strict prefix.

For a rejected offset a coprime to the anchor, define its neighborhood by

    N_n(a) = { b : 0<b<a, some prime q divides n-a and tau(q)=b }.

ActualOwnerHall.actualNeighborhood_iff_gcd proves that this is exactly

    { b : 0<b<a, b is actually selected, gcd(n-a,n-b)>1 }.

Every eligible prime label and its actual owner is included. The
nonemptiness theorem comes from the actual greedy ledger, not from an
assumed covering assignment. The type of rows may retain several distinct
labels at one offset. Owners have one global capacity each.

## 2. Exact minimum excess theorem — Lean

Let I and O be finite row and owner types. Let N(i) be the complete legal
neighborhood of row i, d(i) a natural-number demand, and c(o) a
natural-number capacity. Every positive-demand row must have at least one
legal owner.

A row of demand d(i) is split into d(i) individual units. A legal
allocation sends every unit to an owner in N(i). If L(o) is the number of
units sent to owner o, its positive excess is max(L(o)-c(o),0).

The certified equivalence is

    a complete legal allocation with total excess <= E exists
      iff
    for every row set U,
      sum_{i in U} d(i) <= sum_{o in N(U)} c(o) + E.

Equivalently, the least possible total excess is

    Delta = max_U (sum_{i in U} d(i) - sum_{o in N(U)} c(o))_+.

Main declarations:

- WeightedHall.fullAllocation_iff_maximumDeficit_le
- WeightedHall.optimal_fullAllocation_exists
- ActualOwnerHall.actual_fullAllocation_iff
- ActualOwnerHall.actual_optimal_allocation

The proof replicates row demands and owner capacities into finite tickets
and applies Mathlib's finite Hall theorem. A single shared reservoir of E
extra tickets represents a total deficit allowance, rather than E extra
capacity separately at each owner. After matching, reservoir units are
routed to legal owners. Their total number bounds total positive excess.
The converse follows by summing complete legal neighborhoods.

The nonempty-neighborhood hypothesis is necessary for the complete
allocation statement. A reservoir can absorb a row with no legal owner,
but it cannot turn that row into a complete legal allocation. The module
checks this boundary explicitly.

These statements are over natural-number units. The usual rational
interpretation divides all demands, capacities and loads by one common
positive denominator. That interpretation is written here; a general
Rat/Real scaling adapter is not separately certified. The actual n=11
scaling below is kernel checked. The scalar-barrier module, in contrast,
is already formalized directly over Rat.

## 3. Owner-pool form — Lean

For an owner pool B, let

    trapped(B) = { i : N(i) is a subset of B }.

Then

    Delta = max_B
      (sum_{i in trapped(B)} d(i) - sum_{o in B} c(o))_+.

The declarations maximumDeficit_eq_trappedMaximumDeficit and
fullAllocation_iff_trappedMaximumDeficit_le certify this equality.
ActualOwnerHall.actual_fullAllocation_trapped_iff specializes it at the
same actual endpoint.

To see the equality, any row set U lies inside trapped(N(U)).
Conversely, the neighborhood of trapped(B) is contained in B. Nonnegative
demands and capacities give the two inequalities. Thus the exact
arithmetic question can be stated in terms of the total demand that one
actual owner pool traps.

This compression does not weaken the cut family to individual rows,
the full row set, or connected components.

## 4. Smallest genuine-history hidden cut

At n=11 the selected offsets are

    [0,1,2,4,10],

and S(11)=37/20. The Lean theorem n11_greedy proves that this exact finite
set satisfies the original greedy predicate with its unrestricted Nat
quantifiers. This is stronger than checking only a displayed scan output.

All rejected offsets are coprime to the anchor 11. Their complete positive
earlier-owner neighborhoods are:

| Row a | n-a | All legal owners b | Shared prime labels |
|---:|---:|:---|:---|
| 3 | 8 | {1} | 2 |
| 5 | 6 | {1,2} | 2,3 |
| 6 | 5 | {1} | 5 |
| 7 | 4 | {1} | 2 |
| 8 | 3 | {2} | 3 |
| 9 | 2 | {1} | 2 |

Owners 4 and 10 have no incident rejected rows. They contribute no capacity
to any neighborhood. The graph is connected, because row 5 joins owners
1 and 2.

Give row a demand 1/a and owner b capacity 3/(4b).
Every singleton cut passes. The full-row cut also passes:

    total demand = 2719/2520 < 9/8 = total neighborhood capacity.

But U={3,6,7,9} has neighborhood {1} and

    demand(U) = 1/3+1/6+1/7+1/9 = 95/126,
    capacity({1}) = 3/4,
    deficit = 95/126-3/4 = 1/252.

The exact maximum deficit is 1/252. At common scale 2520 the demands are
[840,504,420,360,315,280] and capacities [1890,945]. Lean proves that the
maximum positive cut deficit is 10, all singleton and full-row checks pass,
and the proper cut above has demand 1900 against capacity 1890.
The actual graph, the compact graph used in this calculation, and the
reciprocal scaling are linked by kernel-checked equalities.

The exact minimum multiplier K in capacities K/b is 95/126.
The bad subset proves necessity. Assign rows 3,6,7,9 to owner 1 and rows
5,8 to owner 2. The latter load is 13/40 <= 95/252, so this multiplier is
feasible. This optimization and its exact value are independently replayed
with rational arithmetic, exhaustive cuts, maximum flow and an explicit
allocation; the general multiplier optimization is not an additional
Lean declaration.

Minimality is computational: the independent replay examines every
2<=n<=10. Each complete seed-free rejected-row graph has at most one usable
positive owner. For such a graph the global cut implies every subcut for
all nonnegative weights and capacities. Therefore n=11 is the smallest
endpoint admitting this hidden weighted cut. This is a falsifier of the
singleton-plus-global-cut shortcut, not of Erdős #460 or of a specific
asymptotic tariff.

## 5. Retiring the previous scalar compression — Lean over Rat

PR #165 proved useful chronological prime-witness injections. Its written
coarse conversion was

    K <= (1+(B-1)S(n)) * log(n)/log(Y+1).

For K distinct positive offsets at most B, K<=B. If
L=log(n)/log(Y+1)>=1, the corresponding abstract inequality follows merely
from S(n)>=1:

    K <= B = 1+(B-1)
      <= 1+(B-1)S(n)
      <= (1+(B-1)S(n))*L.

ScalarBudgetBarrier formalizes the exact rational algebra, every finite
nonnegative weighted combination, selection of offset 1, the full strict
rational cost bound S(n)>=1, the distinct-positive-offset cardinality
bound, and their direct composition.

In particular all these scalar constraints admit C=1 simultaneously.
No supply of distinct offsets within the stated bounds can make this
particular scalar compression prove C>1. The real logarithmic
specialization is written; no analytic logarithm inequality is smuggled
into the rational theorem.

This corrects the earlier description of the wall as merely missing
sufficient lifted supply. The finite prime-injection theorem remains
valid. The barrier does not apply to multiple labeled rows at one offset,
or to a single shared owner inventory across all blocks, which the
weighted Hall formulation retains.

## 6. Exact remaining implication — written, open

The all-endpoint supply and localized analytic estimates in draft #170
remain written inputs; this branch does not certify them.
Its strict full-cost quantity is S(n), X=log(n), with one global capacity

    c_n(b) = X/(sqrt(log X)*b)

at every actual positive selected owner. Its high-band row families retain
their labels and normalized weights w_n(r).

A sufficient missing arithmetic statement is: for every C and every
epsilon>0, for all sufficiently large n, S(n)<=C implies that every owner
pool B at this SAME n satisfies

    sum_{r : N_n(r) subset B} w_n(r)
      <= X/sqrt(log X) * sum_{b in B} 1/b + epsilon*X.

Equivalently, maximum complete-neighborhood deficit is o(X) along every
hypothetical bounded-full-cost sequence. With the written demand supply
D(n)>=c*X, the all-owner pool would give

    c*X <= X*S(n)/sqrt(log X) + o(X) = o(X),

a contradiction. This implication is not established here. Finite Hall
sufficiency itself does not prove the arithmetic bound. In fact the
all-row cut already shows how strong that bound must be under the
hypothetical bounded-cost condition.

The next arithmetic target remains middle-range blocker labels acquired
at offsets much larger than their prime, and their reuse across target
primes and scales. A successful bound must charge each actual owner once
and control trapped weighted demand at the same endpoint. No average,
density-one statement, primorial restriction or truncated bounded sum
can replace that requirement.

## 7. Verification and reproduction

Run from the exact checkout:

    bash research/weighted-hall/check.sh

The script enforces the Lean and Mathlib pins, recompiles the unchanged
acquisition core and all three new modules with warnings as errors, checks
49 named transitive axiom reports, rejects proof bypasses, runs negative
audit controls, and executes both independent Python replays in normal and
optimized modes.

An installed Lean executable can be selected with ERDOS460_LEAN_BIN.
An already pinned Mathlib library search path can be supplied with
ERDOS460_MATHLIB_PATH. Without that override the script uses lake env.
ERDOS460_AUDIT_DIR controls where evidence logs are retained.

The Hall replay checks 5,141 small finite configurations against exhaustive
row cuts, trapped-owner cuts, integer maximum flow and independent split
allocation enumeration. It compares independent gcd/factor scans through
n=256 and complete legal graphs through n=96, including the n=11 minimum.
The barrier replay covers 750 rational scalar cases, 64 conic combinations
and 1,194 actual full-cost budgets through n=400.

The dedicated workflow checks out github.event.pull_request.head.sha or
github.sha explicitly. Its source is this branch's exact head. A queued
run is not a successful certificate, and a parent or earlier-head run does
not certify a new head. The full repository's unrelated analytic targets
are outside this finite audit.

## Provenance

- [Classical finite Hall source at the exact Mathlib pin](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Hall/Finite.lean)
- [Unchanged acquisition core](https://github.com/Svyable/erdos-460/blob/845af1dce4134112504e8f0458cb1a33a0131ea5/research/AcquisitionFixedPoint.lean)
- [Earlier backward-cofactor draft #165](https://github.com/Svyable/erdos-460/pull/165)
- [Necessary weighted owner cuts #185](https://github.com/Svyable/erdos-460/pull/185), inspected at 8cab0786687bc8ab50f828588bfaf1e1d6ddf3b3
- [Causal rigidity and written fractional gate #186](https://github.com/Svyable/erdos-460/pull/186), inspected at c78f412916b0e5b8c66792b172ff21642461cbf2
- [All-endpoint seed retirement #170](https://github.com/Svyable/erdos-460/pull/170), inspected at d327350599674839c2bc544013d803aba396c6e7

The initial geometric derivation preceded inspection of those research
drafts. This follow-up deliberately uses their pinned definitions and
identifies the classical matching donor. AI-assisted work; draft only.
No merge, Palomar registration or upstream submission.
