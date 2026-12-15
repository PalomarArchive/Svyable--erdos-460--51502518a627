# Four-q window: rejection matching and exact obstruction

Status: finite supporting theorem, not a resolution of the strict middle
band or the all-input divergence problem. Isolated branch based on main
2dd20eeff17a6455433680dd3c74eb99b758ef57, Lean 4.36.0.

## Source and scope audit

PR #43 was requested at 4615315803303240d40ed0b18f5d8ad61520fbdc.
Live head 72e67ff67ed28a400afadac8103fb898c4b7a89d advances that revision:
git diff reports changes to Middle.lean, Middle.md, verify_middle.cpp and
the middle workflow. Escape.md and EscapeCore.lean are unchanged.
PR #44 is unchanged at 4f6aea1b7b177bd998f472df5226fff229e75773.
Both PR heads were fetched and compared; neither branch was modified.
Read their notes and finite theorem statements; the #43 simultaneous-prefix
sieve argument is written, not imported as a Lean theorem. The #44 bracket
concerns the profinite model, not a pointwise selection of an endpoint.
The Escape checker replay passed 9999 anchors, five primorials, the shift,
the corrected q=3 controls and all 88 masks; optimized execution refuses
to run (exit 1). The #44 independent checker passed 3000 antitone and 250
odd-bracket trials under optimized Python. Neither upstream Lean module
was rebuilt here. Another local burner is attacking single-owner CRT
obstructions, so this branch concentrates on mask compatibility instead.

## Exact theorem (written prime/CRT adapter; finite core certified)

Let q>=5 be prime, n>4q, p|n for every prime p<q, and p does not divide n
for every prime q<=p<=4q. Let B(n) denote strict anchored greedy offsets
1<=d<n, not the unrestricted sequence. All prime offsets through 4q
are anchor-eligible; the only eligible offsets there are 1 and primes
>=q, since a composite below q^2 has a prime divisor below q.
Let

    A0 = {1} union {prime a : q<=a<2q}
    D  = {prime d : 2q<d<=4q}
    R  = {prime p : q<=p<2q}.

By the first-window argument (also follows from the arithmetic below),
every a in A0 is selected. For d in D, every possible collision with
an earlier selected offset a uses an odd prime p>=q, divides n-a and
d-a, and d-a is positive even and <4q. Therefore d-a=2p, a<2q,
p<2q. In particular no choice in D changes the earlier owners capable
of rejecting any other member of D. Define the bipartite graph on D,R
by d~p iff d-2p belongs to A0.

For fixed n the rejected subset S=D\B(n) admits a matching into R:
choose one witness p for each rejected d. If two d use the same p,
the earlier owners are odd, in [1,2q), and congruent mod p. Their
difference is even and smaller than 2p, so they coincide, and d
coincides as well. This proves the necessary Hall constraint. The
concrete gcd-based edge and injection are Lean-certified without a
Mathlib dependency; the adapter to prime witnesses uses ordinary
prime factorization.

Conversely every subset S admitting a matching is realized by
infinitely many n satisfying these eligibility conditions. For matched
p set n mod p to a=d-2p mod p. This residue is nonzero: if p|a,
then p|d=2p+a, impossible for prime d>p. Distinct candidate owners
give distinct residues by the parity argument above. For each unmatched
p choose any nonzero residue not belonging to a candidate edge.
Such a residue exists: A0 has at most 1+(q+1)/2 elements, one of which
is p itself (not a candidate owner since 3p is composite), leaving at
most (q+1)/2 < p-1 candidate residues. Set n=0 mod primes below q,
and n=1 mod all remaining primes through 4q. CRT supplies an infinite
progression of n>4q. Exactly S is rejected; every eligible d has an
earlier collision iff its edge is activated. This proof concerns
acceptance, not rough/proper labels. The CRT converse and full graph
classification are written and regression-checked, not Lean-certified.

Thus the exact infimum over this CRT family of W_n((2q,4q]) equals

    sum_{d in D} 1/d - maximum_matching_weight(D,R),

where a matched d contributes 1/d. The infimum is attained by an
infinite progression for every q. In particular
|B(n) intersect D| >= max(0,|D|-|R|).
The q=5 graph is 11--5,17--5,19--7, with 13 isolated.
Only six masks are possible; simultaneous rejection of 11 and 17
would require n=1 mod 5 and n=2 mod 5. The optimum is to reject
11 and 19, leaving 13 and 17, weight 30/221. The kernel theorem
q5_actual_scan is stronger than the graph assumptions: for any scan
with n>20, 6|n, and 11 and 17 eligible, at least one is selected.

## Why this does not close the middle

For primorial n=P(Y), q is the next prime and all primes above Y are
anchor-eligible; the theorem applies when n>4q. The fixed multiplicative
window contributes O(1/log q), so even a sharp positive lower bound
there does not give divergence. No implication is drawn from
divergence on primorials to all-input divergence.

For J>=1, the #43 shell bound O(1/log A) summed dyadically over
(Y^j,Y^(j+1)] gives O(log((j+1)/j)+1/(j log Y)).
Over j<=J this is O(log(J+1)+log(J+1)/log Y), truncated at the
strict sqrt(n) cutoff. Every fixed J costs O(1); a growing J is
not controlled by a constant from this estimate alone. Removing a
fixed-power tail n^theta<=a costs O_theta(1) and leaves the same
logarithmic middle obstruction. The factorization classification
on (Y^j,Y^(j+1)] is at most j+1 prime factors counted with
multiplicity, and at most j since every factor is strictly >Y
for Y>=2 (a<=Y^(j+1) excludes j+1 factors). This does not bound
the greedy acceptance of composite offsets.

The live #43 Middle.md gives a written lower bound c log Y on distinct
qualifying witness prime reciprocal mass for every assignment, along
with the new counterexamples to unit-cost transfer (Y=13,37).
The obstruction is not the number of first-window masks: an
assigned prime's reciprocal mass can differ from its owner's offset
weight through acquisition delay or multiple primes at one owner.

Single remaining sufficient lemma on the primorial positive lane,
with the #43 qualifying restriction retained:
there exists T(Y)>0 with T(Y)=o(log Y) such that for every sufficiently
large natural Y some assignment of a blocking prime to every
rejected offset 1<=d<=floor(sqrt(P(Y)-1)) has

    sum_{Y<a<=D, a selected} max(H_a - T(Y)/a,0) = o(log Y),

uniformly as Y tends to infinity. Here H_a is the sum of reciprocal
distinct assigned primes with at least one use satisfying
p/Y^2 <= a < d <= p^((log_2 log_2 p)^4), as in #43.
If proven and the written #43 sieve lemma is validated, its transfer
inequality gives M(Y) >= (c log Y - o(log Y))/T(Y) -> infinity.
This rules out bounded primorial subsequences only; it is not a proof
of the original divergence claim. No evidence here proves the lemma
or its negation. The negative lane still requires a uniform bound
on M(Y) along an unbounded sequence, not merely a finite optimum.

## Replay and certification

From the isolated repository checkout, with Lean 4.36.0:

    lean -DwarningAsError=true research/FourQWindow.lean
    python3 -O research/four-q-window.py

Both exited zero. Seven printed theorem axiom sets consist solely of
propext, Classical.choice, Quot.sound. The actual offset Scan is a
standalone definition of strict anchored greedy; its equivalence
to Finite.Greedy in translated coordinates is written, not imported.
The first failed Lean check is preserved in attempts (unsupported
tactic and unused binder); repair trace and final check are committed.
The Python code verifies exact matching masks, CRT lifts, two
independent scans, primorial membership where n>4q, and the q=5
minimum. Exhaustive matching lifts through q=31 and optimal/empty
lifts through q=67; exhaustive residue tuples through q=13.
Finite regressions are not asymptotic proofs. No external submission,
priority claim, issue, contact, or merge.
