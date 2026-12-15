# Killed route: uniform earliest-owner harmonic budget

Base: 2dd20eeff17a6455433680dd3c74eb99b758ef57.
Read-only dependencies: PR43 requested 4615315803303240d40ed0b18f5d8ad61520fbdc,
live 72e67ff67ed28a400afadac8103fb898c4b7a89d; PR44
4f6aea1b7b177bd998f472df5226fff229e75773 (observed merged);
PR46 9a16bb3962df943c9619fd30a1992ea1927222d8.
Compare the existing raw-column obstruction on
research/middle-owner-column-obstruction-20261211. The increment here
is a disjoint attribution to the EARLIEST actual positive blocker, not
just overlapping potential column capacities.

## Theorem (written CRT and harmonic argument; Lean structural bridge)

For every integer Y >= 2 and real C > 0, there is a multiple n of
P(Y) and an actual accepted q > Y, q^2 < n, such that the harmonic
mass of strict-middle rejected, anchor-eligible offsets whose
earliest selected positive blocker is q exceeds C/q. Each such
rejected offset belongs to exactly one earliest-owner column.
Therefore even disjoint earliest-owner accounting cannot have a
uniform per-owner multiple of selected weight on primorial multiples.

Proof: let q be the least prime > Y, p the next prime after q,
M = p P(Y), and choose a positive integer K. Put D = q + KM.
Use CRT on all primes r <= D to choose n with residues

    n = 0 (mod r) for r <= Y;
    n = q (mod p);
    n = 2 (mod r) for all other r > Y.

All moduli are distinct; take a representative n > D^2.
The residue at q is 2, nonzero because q >= 3.
Each n-1 residue is nonzero: small primes see -1, p sees q-1
with 0 < q-1 < p, and the other primes see 1. Consequently
n-1 has no nontrivial divisor <= D, so no offset d with
1 < d <= D can collide with the owner 1 (a shared divisor
would divide d-1). All offsets 2 <= a < q are anchor-blocked,
and q is anchor-eligible and hence actually accepted.

For j = 1,...,K put d_j = q + jM. All are strictly in the
middle because d_j <= D < sqrt(n), and all are coprime to n:
a prime dividing d_j is <= D; for r <= Y, d_j = q mod r
is nonzero; at p, d_j = q mod p is nonzero; at all other
primes r > Y, n = 2 mod r is nonzero. Thus all demands
are anchor-eligible. Both n-q and n-d_j are divisible by p.
The first selected positive offset that can block d_j is q:
only 1 precedes q and its collision was excluded. Later
owners cannot change that earliest attribution.

Since q < M,

    q * sum_{j=1}^K 1/d_j >= (q/M) sum_{j=1}^K 1/(j+1),

which tends to infinity for each fixed Y. Choose K to exceed
C, then apply CRT. Y was arbitrary, so the construction also
works with Y tending to infinity. No limiting inference from
the finite controls is used.

## Scope and exact wall

The argument kills a uniform constant bound for earliest-owner
harmonic loads, even after anchor filtering and eliminating all
overlap between attributed columns. It does NOT rule out a
different (e.g. later-owner) assignment, a sieve-thinned demand
family, a bound on total middle weight, or a bound restricted
to exact primorial n=P(Y). The CRT modulus can be extremely large.
The cost of repeated rejections of one prime is not the distinct
reciprocal-prime mass H_a in PR43's written sieve argument.

The next unavoidable obligation for that particular positive
primorial route is still to produce T(Y)>0, T(Y)=o(log Y), and for
every sufficiently large Y an assignment of actual earlier
prime witnesses with

    sum_{Y<a<=floor(sqrt(P(Y)-1))} max(H_a-T(Y)/a,0) = o(log Y)

uniformly, where the sum is over selected offsets and H_a is
the qualifying distinct witness-prime mass defined in Middle.md
at the live PR43 head. This would give primorial middle divergence,
not the all-input theorem. The negative lane still needs a
uniform bound on the whole middle along an unbounded sequence.
No public-registration or novelty claim, no submission.

## Replay and certification

From this directory:

    lean -DwarningAsError=true EarliestOwner.lean
    python3 replay.py
    python3 -O replay.py

Lean 4.36.0, core only. Six declaration-level axiom audits; the
structural bridge proves the selected owner really is earliest
for every progression offset under the finite arithmetic
certificate. The CRT existence, its general verification against
the certificate, and harmonic divergence are written, not
kernel-certified. Four finite exact gcd-scan controls replay
with explicit checks even under optimized Python.
No outside literature audit or new Palomar submission.
