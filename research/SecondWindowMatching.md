# Second-window acceptance: exact CRT matching and an owner-budget barrier

Base 2dd20eeff17a6455433680dd3c74eb99b758ef57, isolated research branch.
PR #43 pinned 4615315803303240d40ed0b18f5d8ad61520fbdc, live
72e67ff67ed28a400afadac8103fb898c4b7a89d (Middle.md and light_charge
added); #44 live equals 4f6aea1b7b177bd998f472df5226fff229e75773.
Written proofs and exact finite replay, not Lean-certified. Neither
Palomar nor upstream submission; no merge. This does not solve #460.

## Exact second-window theorem

Let q>=7 be prime, n>4q, every prime below q divide n, and every prime
in [q,4q) not divide n. Write P for the primes in [q,2q), Q for those
in (2q,4q), and A={1} union P. All anchor-eligible offsets below 4q
are 1 or primes, because q^2>4q. The first window selects A, as in
Escape.md. For d in Q, any earlier positive owner b blocking d
shares a prime p>=q with n-d. Both offsets are odd, hence 2p divides
the positive difference d-b<4q. It follows d-b=2p, p in P, and b<2q,
so b is in A. Conversely, b=d-2p in A and n=d mod p imply that b
blocks d. Thus rejection is exactly the existence of such an edge
with n=d mod p. No new positive owner from Q can block another Q
offset within this window.

A single p in P can block at most one d in Q: two such d would
differ by a nonzero multiple of 2p, at least 2q, but Q has width 2q.
Make a bipartite graph with an edge (d,p) iff d-2p belongs to A.
A requested rejected set R subset Q is realizable (with all
candidate primes still anchor-eligible) iff R can be matched into P.

Necessity: assign any actual blocking prime to each rejection.
The preceding argument makes the assignment injective.

Sufficiency: given a matching, prescribe n=d mod p at its matched
p. This residue is nonzero because d>p is prime. For unmatched p,
choose a nonzero residue avoiding all neighboring d. Such a residue
exists: Q contains at most q-2 primes, since of its q odd integer
positions, 3q and 3(q+2) are distinct composites in the interval
(q>=7). Meanwhile p-1>=q-1. At all primes below q prescribe zero,
and at all primes in Q prescribe 1. CRT realizes these independent
residues; add a multiple of the modulus to make n>4q. Only the
matched d can be rejected, and each is rejected. This is an exact
finite characterization, not just a sufficient CRT construction.
By Hall's theorem the equivalent obstruction is a subset S of R
with fewer than |S| neighbors. For all R the minimum second-window
harmonic weight is the total sum over Q minus the maximum weighted
matching (weight 1/d on the matched offset). No prior rough/proper
mask is assumed; fixing residues in addition restricts this graph.

At q=11, d=23 and d=41 both have exactly one possible blocker prime,
11, with owners 1 and 19 respectively. Each rejection is individually
realizable, but the two together are impossible: n cannot have
residues 1 and 8 modulo 11 simultaneously. This is a genuine Hall
obstruction beyond the first window, not an anchor eligibility trick.

For d<3q the only possible owner is 1, and the only possible
blocker is (d-1)/2 if prime. In particular primes d in (2q,3q)
congruent to 1 modulo 3 are forced (since (d-1)/2 is divisible
by 3 and exceeds 3). For n=P(Y) and q the next prime, all the
hypotheses hold once n>4q. The exact bound is only on a fixed
multiplicative range; its harmonic contribution is O(1/log q).
The modulus of the mask construction is the product of primes
below 4q, with log cost Theta(4q)=Theta(q), by Chebyshev. It does
not control the full middle band.

## Killed route: a uniform harmonic blocking mass per owner

For every integer Y>=2 and every real K>0, there is a multiple n of
P(Y), with q the least prime >Y as its first nontrivial accepted
offset, and a prime p>q owned by q, for which the harmonic mass of
anchor-eligible later offsets in (Y,sqrt(n)) blocked by this
single owner exceeds K/q.

Proof: fix q and any prime p>q. Let M=P(Y). All offsets d=q+jMp,
j>=1, are coprime to M and congruent to q modulo p. The reciprocal
sum of these offsets diverges as the number of terms grows (fixed
Y,p). Choose D containing sufficiently many terms and p. Prescribe
n=0 modulo primes <=Y, n=q modulo p, and n=1 modulo every other
prime in (Y,D]. CRT gives n; add a multiple of its modulus to
ensure n>D^2 and n>4q. No prime >Y and <=D divides n, so each
chosen offset d<=D is anchor-eligible. The first-window argument
(or just the first omitted prime lemma) forces q accepted. Every
chosen d shares p with n-q, and is rejected. The sum exceeds K/q.
One can take Y tending to infinity and choose D for each Y,K.
The modulus is P(D); for large D choose the CRT representative
in [P(D),2P(D)) to guarantee n>D^2 and log n=Theta(D). This does not extend suppression past
the logarithmic scale in n by itself.

This disproves a universal constant multiple of the owner's own
weight for the full harmonic union of its eligible blocked
progressions, even for actual greedy owners on primorial multiples
and with strict middle cutoff. It does NOT disprove a bound on
the deduplicated distinct reciprocal-prime load H_a (only one
prime is used here), a bound along exact primorials, or existence of
a favorable assignment avoiding multiply blocked offsets. It is
not a bounded-subsequence construction.

## Remaining middle wall

The fixed shell bound of Escape.md gives O(1/j) for the block
(Y^j,Y^(j+1)] by dyadic summation, hence O(log J) for the first J
blocks, and O(1) beyond any fixed power n^theta. The matching theorem
does not replace this by a summable bound. Live PR #43 gives a
written lower bound c log Y on reciprocal mass of assigned distinct
witness primes in the middle. The exact missing positive lemma is
a transfer to owner weight: for some T(Y)=o(log Y), T(Y)>0, and
every sufficiently large Y, there exists a witness assignment
satisfying sum over middle owners a of (H_a-T(Y)/a)_+ = o(log Y)
uniformly, with H_a as defined in Middle.md (qualifying distinct
prime witnesses, not union of offsets). If true, M(Y) diverges on
primorials, not necessarily on all n. The competing winning negative
target remains exists C for every K exists Y>=K with M(Y)<=C.
Neither is established. No covariance-model result transferred.

Replay: python3 -O research/second-window-matching.py
Explicit checks survive optimization; independent gcd scan vs CRT
matching enumeration. See output for finite bounds.
