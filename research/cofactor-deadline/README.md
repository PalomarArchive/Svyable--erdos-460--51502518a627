# Erdős 460 — cofactor deadlines, exact questions, strict gain

Status: unconditional finite theorems and conditional reductions only.
The full anchored divergence or bounded-subsequence alternative remains
unresolved. No novelty or priority claim.

Follow-up: [SUPPORT.md](SUPPORT.md) develops disjunctive owner-support
exclusion, a kernel-certified strict gain at n=4469, and a direct rational
mass bound for disjoint supports. The prescribed shallow packing gate
strengthens the earlier one-round sufficient criterion; its uniform
divergence remains open.

## First-principles derivation

For n>0 select offset 0, and scan strictly positive offsets d<n in
increasing order. Select d iff n-d is coprime to every earlier selected
mark. Every selected mark is pairwise coprime to the other selected
marks. Each prime p<=n has a unique acquisition offset tau(p): its own
prime mark forces acquisition by n-p. A rejected eligible row contains
a prime acquired strictly earlier. If a prime of a row is first acquired
at that row, all its prime factors are acquired simultaneously.

Let U be any sound upper envelope of the positive selected offsets.
A clean-except-p row d is anchor-eligible, contains prime p, and has no
earlier possible owner in U for any other prime factor q of n-d.
The row itself need not belong to U. Then

    tau(p) <= d,
    selected(d) iff d <= tau(p),
    rejected(d) iff tau(p) < d.

Indeed if p were acquired after d, an earlier selected blocker q!=p
would be necessary. Anchor eligibility eliminates owner zero; soundness
of U places its positive owner in U, contradicting the clean-except
condition. If tau(p)=d, the owner is selected and synchrony follows.
This is a chronological deadline even for a rejected row, not merely
spacing or product capacity. Any later occurrence of p is excluded
from U. Recompute clean-except deadlines with this pruned upper bound
and force rows with no earlier remaining possible owner.

The finite exact ledger (main research/AcquisitionFixedPoint.lean)
already characterizes greedy history: the new rule extracts information
from it rather than claiming an extra independent axiom. Mere pairwise
feasibility of selected-owner marks or a witness-prime packing need not
enforce these chronological deadlines.

## Comparison performed after the initial derivation

Base: f1f50e8 (record full SHA in the PR).
Read merged SemiprimeDeadlines.md and AcquisitionFixedPoint.lean.
Compared PR119 (4af1d0c), PR125 (1a15e80), PR132 (555679b),
PR130 (6b9e401), PR106 (f4cee04), PR131 (5a3045a).
Semiprime deadlines already use large cofactor primes; the present
certificate replaces the size condition by absence of earlier owners
in an arbitrary sound upper envelope. Ordinary first-hit peeling
forces rows with zero possible earlier factors. This rule also uses
rows with exactly one potentially earlier factor, irrespective of
their actual selection. For the same starting U, the deadline-pruned
upper set is contained in the ordinary upper set, with a certified
strict improvement of the subsequent lower set. No draft is imported
and no draft certification is inherited. Spacing/product capacity
remains useful, but is not the source of this strict improvement.

## Exact strict gain and falsifiers

At n=1243, the mark at offset 8 is 1235=5*13*19.
Prime 5 has earlier eligible hits, but 13 and 19 cannot have any
earlier positive hit at offset <8. Thus tau(5)<=8 even without
knowing whether row 8 is selected. Offset 18 has mark
1225=5^2*7^2; it is excluded by the deadline, though it survives
the ordinary first upper peeling. Offset 32 has mark 1211=7*173;
its only possible positive earlier hits of 7 are 4,11,18,25.
The anchor excludes 11; the first row excludes 4 and 25 via 3;
the new deadline excludes 18. Prime 173 cannot have an earlier hit.
Hence 32 is selected and 32^2<1243. Both the strict gain and the
ordinary-envelope failure are Lean theorems (Controls.lean).

The false strengthening "every clean-except row is selected" has
smallest endpoint n=5: row 3 has mark 2, already acquired at row 1
(mark 4). Kernel checked; replay enumerates all smaller endpoints.
The strongest local replacement is the exact selection/rejection
equivalence above. The first deadline need not equal acquisition:
at n=73, tau(13)=8 but the first clean-except-13 deadline from the
full candidate envelope is 60. Row 60 remains in the first pruned
upper envelope but is rejected. Smallest endpoint for these latter
two failures in the exhaustive full scan n=2..150.
First strict-prefix upper gain n=343,d=18; first lower gain
n=1243,d=32; first even-anchor lower gain n=1882,d=41, from
exhaustive strict-prefix replay n=2..3000. Only the stated 1243
fixture is kernel-checked, not minimality of the search results.

## Exact questions

ExactQuestions.lean defines the anchored rational S, unanchored
rule and cost, strict forced T with d*d<n, lower selected offsets
d<L and deep forced offsets L<=d<=D with F*d<p for every prime
factor p. Unit marks are vacuously rough; offset n is excluded.
It proves shift of the actual sets and exact shifted cost identity
for n>0. The comparison S(n)<=2*unanchoredS(n+1)<=2*(1+S(n))
implies divergence and bounded-subsequence equivalence. The lower
and deep terms are disjoint subsets of the same selected support.
Their sum is <=S(n) for F>=1, and a uniform bounded upper remainder
would give divergence equivalence. That upper remainder is a
hypothesis, not proved at analytic cutoffs.

Diverges uses natural integer thresholds for rational costs;
BoundedSequence is its exact negation, with an explicit endpoint
function required to satisfy k<=seq(k). A bounded sequence for S
forces T, every chosen deadline depth, and lower+deep to be bounded
at the very same endpoints and budget. No such S-bounded sequence
is constructed. Primorial endpoints are the exact products of all
primes <=Y; positivity, monotonicity, unboundedness, equivalence of
cutoff and endpoint quantifiers and the logically correct one-way
transfer are proved.

For every fixed D>=1 and N, the explicit actual endpoint
n=(D+1)!*(N+1) has n>D, n>=N and exactly one positive selected
offset <=D, namely 1. The prefix cost is 1. This proves that fixed
prefix analysis cannot settle the full question, not that the
unbounded factorial endpoint sequence has bounded full S.

See ANALYTIC.md for the remaining mathematical implication, not
a certified analytic proof.

## Replay and scope

Run bash research/cofactor-deadline/check.sh from the repository root.
It builds the merged core and the eight package Lean modules in an isolated
temporary directory with Lean 4.36.0 and warnings fatal, checks every
named axiom audit, independently replays the compiled modules with
leanchecker, and runs both exact Python regressions in normal and -O modes.
The replay uses independent direct gcd scans and factor-reservation
scans for the small inputs; larger primorial tests use a truncated
prime-event sieve (factors greater than the strict cutoff cannot
conflict inside the prefix). Exact Fraction comparisons, including
shift, joint support and weighted mass; no averaging is used to assert
pointwise divergence. See the original check.log; the support extension's complete current replay is in
support-check.log and VERIFICATION.md. No full Lake build, independent
mathematical referee review, Comparator or external submission.
