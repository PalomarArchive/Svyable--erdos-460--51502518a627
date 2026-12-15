# Fixed-arity owner constraints cannot recover greedy histories

Status: **written unconditional obstruction**, independent exact Python replay;
Lean finite bridge is a candidate until exact-head CI passes. No claim to
solve the full pointwise question. First-pass derivation was clean-room.
Base: f1f50e81bb4cd59aa74103974ea60395b4770859, Lean/mathlib v4.36.0. Strict anchored convention,
all positive offsets 1 <= a < n. Coordinate m=n-a is used below.

## Exact closure

Let A contain the positive translates; keep n as anchor separately.
Assume pairwise coprimality, anchor coprimality, 1 in A, and complete
prime ownership. For each prime p <= n its unique selected owner o(p)
is a translated integer in A union {n}. Then greediness is equivalent
to max_{p|m} o(p) >= m for every 2 <= m <= n. For a selected m the
owners are m; a rejected m must have an earlier owner. Conversely,
if m is missing and has no earlier owner, all its prime owners are
strictly below m, contradicting the inequality. The unit is separate.

Define k-local completeness: whenever 2 <= m < n is coprime to the
anchor and has at most k distinct conflicting positive owners, some
such owner is >= m. This is necessary for every true scan. At full
arity |A|, with admissibility, anchor and the unit, it is sufficient
even without a separate prime-cover hypothesis (Lean bridge).

## Theorem: arbitrary fixed arity fails, with just one omitted mark

For every k >= 1 choose B large and let P be the product of all odd
primes <= B, with P>B+2 and at least k+1 odd primes p satisfying
2p+2 <= B. Set n=P+2. Run the strict anchored descending greedy scan,
but prohibit the single translate P (offset 2). Call this modified
history H. It is *not* a genuine scan for n.

The first positive mark P+1 is selected: it is consecutive to n.
The genuine scan also takes P, which is coprime to P+1 and P+2
(P is odd). Every other omission from H has a genuine earlier
conflict relative to H. Every prime has an owner, since P is
composite and every prime translate is still eligible.

For any odd prime p with 2p+2 <= B, the translate x=P-2p is selected
in H. Indeed, if an earlier selected y>x (including n) shares a prime
q with x, then q <= y-x <= 2p+2 <= B. The mark x is odd; hence q is
odd and q|P, so q|2p, forcing q=p. The only multiples of p above x
and at most P+2 are P-p and P. P-p is even, so cannot be selected
after P+1 (and is not the anchor). P is expressly prohibited.
Contradiction. Thus x is forced by the remaining genuine decisions.

Distinct small primes p give distinct selected x, each sharing p
with P. Consequently P has at least k+1 distinct later owners.
Every k-local test passes: the sole deficient candidate P is outside
the tested arity. H is pairwise coprime, complete in prime ownership,
includes the anchor and unit, and differs from a genuine decision
rule at exactly one prescribed mark. This proves the obstruction
for every fixed k and arbitrarily large actual endpoints.

## Sharp binary falsifier

At n=107, P=105=3*5*7. Full replay with the single prohibited mark
gives selected translates
107,106,103,101,99,97,95,91,89,83,79,73,71,67,61,59,47,43,41,37,31,29,23,17,1.
The only deficient mark is 105, whose three owners are 99,95,91.
The genuine history begins 107,106,105,103,101,97 and differs.

Minimality is global among admissible histories with the anchor, first
positive mark n-1, unit, complete prime ownership and binary-local
completeness, not merely among the tested deletion examples. The
first-positive-mark condition is explicit: the argument does not claim
minimality among arbitrary histories that omit n-1.
For a missing eligible mark m, all its owners are smaller than m.
If binary-local passes, at least three distinct owners conflict;
pairwise coprimality gives three distinct prime factors of m.
Since both n and n-1 are selected, m must be odd: otherwise its
prime 2 owner is one of these larger marks. Thus m >= 3*5*7=105,
and m <= n-2. Hence n >= 107. The same proof gives the lower bound
2 + product of the first k+1 odd primes for k-local failure with
both initial marks selected and complete prime ownership.

Boundary: n=17 with P=15, owners 9 and 5, passes 1-local, fails
2-local. n=1157 with P=1155 passes 3-local, fails 4-local.
No fake history is presented as genuine.

## A genuine prefix bound and an unbounded relaxation error

For the actual greedy scan at n=P+2, offsets 1 and 2 are selected.
If 3 <= a <= B+2 is selected, put d=a-2. The translate P-d must be
odd (the even mark P+1 already selected), so d is even. If d has
an odd prime divisor, it is <=B and already divides the selected
P, a contradiction. Therefore d is a positive power of two.
The true prefix weight is at most 1+1/2+sum_{j>=1} 1/(2+2^j)
<= 5/2, uniformly in B.

The modified history includes a=2+2p for every odd prime p with
2p+2 <= B. Its prefix weight is at least the sum of 1/(2+2p)
over these primes, which diverges by Euler's divergence of the
prime reciprocal series. Thus the relaxation can change prefix
weight by an unbounded amount even at the same n. The bound on
the true prefix is **not** a bound on its full tail.

## Hypothesis ledger / exact wall

Source: strict anchored Greedy from Finite.lean at the base SHA.
The Lean candidate proves exact full-arity closure, the one-hole
forced-owner bridge, injective owner cardinality, local failure,
true odd-factor confinement and the concrete 107 controls.
The abstract bridge assumes an actual GreedyExcept history and the
explicit finite divisibility and small-prime hypotheses; existence
by finite descending scan, primorial construction, global minimality,
the even-gap step, Euler divergence and prefix sum are written.
None of the fake history's later selections is transferred to the
genuine scan. No analytic hypothesis or external theorem about
short intervals is supplied.

EXACT WALL: the actual same-endpoint harmonic tail after B+2,
in particular joint lower + deep-rough growth (or boundedness),
remains uncontrolled. Full-arity closure is exact but is not a
uniform reciprocal lower estimate. No finite-prefix truncation
or bounded fake sequence resolves the original apex.

## Reproduction

    python3 research/owner-arity/replay.py
    lake build Finite
    lake env lean -DwarningAsError=true research/owner-arity/OwnerArity.lean

CI checks out exact PR head, checks the pinned toolchain, runs
the independent checker, builds Finite, elaborates the Lean module,
and checks all 14 printed axiom rows against the standard whitelist.
A pending check is not a certification.
