# Unbounded unique-owner blocking budget (Erdős 460)

Research-only: a killed charging route, not a resolution of the strict
primorial middle band. Base 2dd20eeff17a6455433680dd3c74eb99b758ef57.
Live PR #43 head 72e67ff67ed28a400afadac8103fb898c4b7a89d (requested
4615315803303240d40ed0b18f5d8ad61520fbdc is an ancestor; Escape.md hashes
identical). PR #44 head matches 4f6aea1b7b177bd998f472df5226fff229e75773.
Read the live Middle.md and Middle.lean; their prefix-cover lower bound
is written, and their finite transfer is separately checked as reported
in #43. No covariance claim transferred from #44.

## Exact killed statement

For an anchored greedy scan B(n), let U_q(n,R) consist of offsets
d in (q,R] with gcd(n,d)=1 which are rejected and for which the set of
pairs (b,r) with b an earlier accepted offset and r a prime dividing
both n-b and n-d consists of the single pair (q,p), for some prime p
(which may be fixed for the whole family). There is no absolute
constant C bounding q times the sum of 1/d over U_q(n,R), even if
P(Y) divides n, Y<q<R<sqrt(n), and Y tends to infinity.

More precisely, for every integer Y>=2, K>=1, T>=1, there exist
n,p,q,R with P(Y)|n, Y<p<q<R<sqrt(n), q/p>=T and K distinct
anchor-eligible rejected prime offsets d in (q,2q) <= R,
each with the same unique prime p and unique owner q. Their harmonic
weight exceeds K/(2q). Thus even restricting to uniquely attributable
rejections does not salvage a uniform per-owner multiple. The same
example kills a uniform per-owner bound on 1/p in units 1/q.

## Written proof

Choose prime p>Y. The prime number theorem in the fixed reduced
arithmetic progression 2 mod p supplies arbitrarily many primes
in [X,2X), for sufficiently large X (p fixed during this choice).
Choose K+1 such primes q=r_0<r_1<...<r_K=R, with q>=Tp.
Take n by CRT, congruent to 2 modulo p, to 1 modulo every r_i,
and to zero modulo every other prime <=R. Add a positive multiple
of the CRT modulus so n>R^2. All primes <=Y divide n; n is even.
The anchor-eligible offsets below q are 1 and powers of p.
Every r_i is anchor-eligible, since r_i is prime and n=1 mod r_i.

For any earlier accepted b<q, a common prime s of n-q and n-b
divides q-b, so s<q. If s differs from p then s divides n, contrary
to anchor eligibility. If s=p and b=1, then p divides n-1, impossible.
Otherwise b is a power of p; p divides b and n-b, again impossible
since n=2 mod p. Thus q is accepted, and p divides n-q.

Every later r_i is rejected by p, which divides n-r_i. If another
prime s divides n-r_i and n-b for an earlier accepted b, it divides
r_i-b. All accepted offsets and r_i are odd, since n is even and
they pass the anchor. This positive even gap is less than 2q.
A prime s>=q cannot divide it: a quotient >=2 exceeds the bound,
and a quotient 1 would make the gap an odd prime. A prime s<q
other than p divides n and cannot block an anchor-eligible offset.
So s=p. Pairwise coprimality makes q the only accepted owner of p.
Each r_i<2q gives 1/r_i>1/(2q), proving the claimed load.

The construction is **not** a bounded-subsequence witness: the CRT
modulus includes all but the designated primes through R, and n
can be enormous. It controls no offsets above R. In particular it
does not realize the exact residues of n=P(Y) or show that its middle
mass is small. It does not rule out an aggregate charging bound
across owners, a scale-restricted bound, or a strict-primorial bound.

## What the priority lanes leave

The shell bound of Escape.md, summed on (Y^j,Y^(j+1)], gives
O(log((j+1)/j)+1/(j log Y)) per block and O(log(J+1)) across the
first J blocks (the dyadic sum or integral gives the latter directly).
For any fixed theta>0 the portion above n^theta costs O_theta(1).
This does not control a growing batch with J tending to infinity.
For strict n=P(Y), anchor eligibility is exactly Y-roughness.
Up to Y^2 an eligible offset >1 is prime; up to Y^3 it has at most
two prime factors counted with multiplicity, and up to Y^4 at most
three. This controls offset factorization, not the factors of n-a.
The charge above uses actual selected owners, not arbitrary residues
as a surrogate for acceptance, and separates anchor-owned rejections.

The live #43 lower bound forces Omega(log Y) distinct reciprocal
witness-prime mass (written, conditional on its sieve input). Its
light-charge transfer leaves acquisition delay and multiplicity.
The present result rules out replacing those by a universal
per-owner constant based only on primorial divisibility or unique
blocking. It does not establish the lower bound independently or
attack the actual n=P(Y) residues. The next precise obligation is
still to control the total heavy-owner excess for strict primorials:
for some T(Y)>0 with T(Y)=o(log Y), select a witness assignment with
sum_{Y<a<=floor(sqrt(P(Y)-1)), a accepted}
max(H_a-T(Y)/a,0)=o(log Y), where H_a is exactly #43's qualifying
distinct witness-prime reciprocal mass. This sufficient lemma
would rule out bounded strict-primorial middle mass, not prove
all-input divergence. Alternatively a bounded strict-primorial
subsequence would refute full divergence. Neither has been proved.

## Finite core and replay

OwnerBudgetWall.lean states the anchored prefix rule in offset
coordinates, proves prime factor existence from the core-only
PrimeLike definition, and proves delayed_owner_accepted and
unique_cluster_blocker with explicit arithmetic hypotheses. The
latter's parity hypothesis is supplied by even n and the anchor in
the written proof. CRT, prime supply, the rational weight ratio
and the equivalence with Finite.Greedy are written, not kernel-checked
in this module. No new axiom or admission. The original full target
and its statement are unchanged.

    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/OwnerBudgetWall.lean
    python3 -O research/owner_budget_wall.py

Lean exit 0, all three printed declarations depend only on
propext, Classical.choice, Quot.sound. Exact finite replay: five CRT
constructions, Y=2,5,11,19,29, K=4,8,12,16,24; direct GCD scan
agrees with residue owner scan including all blocker pairs on
anchor-eligible rejected offsets. Largest observed q/p=275.065,
charge ratio 17.929189. No priority claim, no external submission.

Fresh-copy replay: compiled the standalone source to
`OwnerBudgetWall.olean` in a new temporary directory and ran
`LEAN_PATH="$tmp" leanchecker +leanprover/lean4:v4.36.0 -v OwnerBudgetWall`.
Kernel replay exited 0. This is a fresh-process replay of the finite
module, not independent human review or a full project build.
