# Deadline supports: exclusion and additive reciprocal mass

Status: unconditional finite theorems. The uniform divergence of the
full anchored sum remains open, as does an explicit unbounded sequence
with bounded full sum. These results extend PR158 at
`f52c3dec65b4e492b986a2a2bd677af05abb9ae7`; they do not claim mathematical
priority. The anchored model and strict positive offsets are unchanged.

## One deadline, several possible owners

Let U contain all positive selected offsets. A certified deadline
tau(p) <= D for a prime p not dividing n forces an actual selected owner
into the complete support

    B(p,D,U) = {a : 0<a<n, a<=D, U(a), p divides n-a}.

The actual owner can remain unidentified. Every selected row b must be
compatible with at least one member of B: either a=b, or n-a and n-b
are coprime. Thus b is rejected if it conflicts with every possible
owner. The conflicting prime can change from one alternative to another.
This uses synchrony of the whole selected mark, not just the prime label
whose acquisition is demanded.

`DeadlineSupport.lean` proves this for any sound U and certified deadline,
and supplies the clean-except adapter from the earlier module. The
`SupportPruned` upper bound combines the old `Pruned` bound with all
these compatibility requirements. Its soundness, iteration, containment,
and consequent reciprocal lower bound are certified.

Equal offsets must be allowed in compatibility. At n=3, selected offset 1
owns prime 2 and has mark2, which is not coprime to itself. The kernel
control `self_owner_exception` prevents accidentally excluding an owner
from its own support.

## Exact finite locality in the first round

For U0=Candidate, a clean deadline D>=b cannot exclude a candidate b.
If p divides n-b, b itself is a compatible owner option. Otherwise the
clean-except condition forces the mark at D to be coprime to the mark at
b; D remains in U0 and is a compatible option.

`future_deadline_compatible` proves the general form with U(D) as a
hypothesis. `initial_support_local` then proves that, on b<=H, the first
support-pruning round is exactly computable from deadlines D<=H. This
justifies the strict-prefix replay without reading the full future scan.
The same locality is not asserted for arbitrary later envelopes, which
may have removed the deadline row itself.

## Kernel-certified strict gain

Take n=4469. The row at offset 10 has mark 4459=7^3*13, and its cofactor 13
has no earlier positive occurrence. Hence tau(7)<=10. The only possible
positive owners from U0 are offsets3 and10.

| Offset | Mark | Factorization | Conflict with offset 36 |
| ---: | ---: | --- | --- |
| 3 | 4466 | 2*7*11*29 | prime 11 |
| 10 | 4459 | 7^3*13 | prime13 |
| 36 | 4433 | 11*13*31 | target |

Whichever alternative owns7, offset 36 cannot be selected. Yet36 survives
the previous first deadline upper bound. `SupportControls.lean` proves
both statements and 36^2<4469.

The row at58 has mark4411=11*401. Its earlier possible11-owners are
3,14,25,36,47. Ordinary deadlines eliminate3,14,25,47; the new disjunction
eliminates36. Prime 401 cannot have an earlier positive occurrence.
Therefore58 is selected, 58^2<4469, and the previous first lower bound
misses it. Actual rejection36 and actual selection58 are both kernel
theorems, not conclusions inferred from a numerical scan.

`MassControls.lean` proves the exact strict improvement

    deadlineT(4469,1) + 1/58 <= S(4469).

Independent exact rational replay evaluates the old strict-prefix mass
as 1540853/637560 and the improved mass as 45003517/18489240. The latter
equals the actual strict-prefix sum in this fixture. Those large fraction
evaluations are computational; the inequality and added 1/58 are Lean
theorems. This is a finite improvement, not an asymptotic estimate.

## Count mass without choosing owners

`DeadlineMass.lean` proves a second bridge directly over rational weights.
If each support Bt contains some positive selected at<=Dt, the supports
are pairwise disjoint, and all avoid a certified lower set P, then

    weight(P) + sum_t 1/Dt <= S(n).

This charges each actual owner once while leaving its identity unknown.
No denominator-clearing or integral-flow interpretation is needed.
Pairwise disjointness and disjointness from P are essential. At n=3,
two individually valid copies of the deadline 1/support {1} certificate
would charge 2, but S(3)=3/2. `repeated_valid_ticket_overcounts` is a kernel
counterexample to dropping the nonoverlap requirement. The Python replay
also checks distinct primes sharing an owner at n=7, anchor-owned primes,
and an incomplete possible-owner support.

At4469 the prime 11 deadline 58 has U1-support {36,58}, disjoint from the
old forced lower set. Thus the mass bridge can recover the extra 1/58
without first identifying which member of this two-element support owns11.
This particular support enumeration is computational; the universal mass
bridge, actual selected58, and its added mass are kernel certified.

## Prescribed arithmetic gate toward the full problem

The generic mass theorem alone permits supports supplied from knowledge
of the actual scan. `DeadlinePacking.lean` removes that freedom from the
research gate. Its `ValidPacking` uses only the following prescribed data:

1. U0 is the anchor-eligible candidate set.
2. U1 is one application of the original cofactor-deadline pruning.
3. The lower set is ForcedFrom(U1), restricted to d*d<n.
4. Each prime deadline is certified by CleanExcept relative to U0 and
   satisfies D*D<n.
5. Each complete support is B(p,D,U1); supports are pairwise disjoint and
   avoid the specified lower set.

There is no occurrence of the selected predicate in `ValidPacking` or
its data. The adapter proves that these arithmetic certificates imply
the existential selected-owner validity required by the mass theorem.
The resulting unconditional inequality is

    deadlineT(n,1) + packingCredit(ts) <= S(n).

The exact remaining sufficient statement, `ShallowPackingDivergence`, is

    for every C in Nat, there is N such that for every n>=N,
    some ValidPacking(n,ts) has
    C <= deadlineT(n,1) + packingCredit(ts).

Lean proves that this implies full all-endpoint divergence, and that the
previous OneRoundDeadlineDivergence implies this stronger certificate
gate by taking the empty family. Neither uniform supply statement is
proved here. A bounded full-cost endpoint bounds every legal packing at
that same endpoint. Small or bounded values of this sufficient minorant
would not themselves give a bounded-full-sum counterexample.

One round of support pruning is not exact: the replay checks n=2929, where actual selected
offset 38 is still missed. Fixed-prefix factorial endpoints from the
earlier package still leave their full tails uncontrolled.

## Comparison and verification

Current drafts inspected before implementation included #157 (modular
deadline cliques), #185 (complete-neighborhood weighted owner cuts),
#186 (causal prime-cover rigidity), and #187 (one incident charge per
owner). This change combines uncertainty about the owner with whole-mark
compatibility and obtains direct rational support-family mass. It does
not claim a new max-flow theorem or another proof of full causal-LP
rigidity. All new formal imports are within this package and the unchanged
merged AcquisitionFixedPoint core.

Run `bash research/cofactor-deadline/check.sh` with the repository's pinned
Lean 4.36.0 on PATH. The script freshly compiles the complete dependency
closure with warnings fatal, audits every named declaration, independently
runs leanchecker on each package module, and executes both regression
programs under normal and optimized Python. Multiline axiom reports are
parsed without relaxing the standard-axiom allowlist.

`support_replay.py` cross-checks direct gcd histories against prime-factor
reservation histories, all endpoints 2..4500 in the strict prefix, the
prime endpoint 14759 with added 1/118, exact rational packing bounds,
support completeness and the essential-hypothesis controls. The packing
algorithm supplies a legal deterministic family, not an optimal-packing
claim. No finite enumeration is used to assert uniform divergence.

## Verified replay

The exact proof revision passed a fresh isolated replay with exit 0:
91 standard-only axiom audits, all eight independent kernel replays,
and both regression programs in normal and optimized Python. See
[VERIFICATION.md](VERIFICATION.md) and [support-check.log](support-check.log).
