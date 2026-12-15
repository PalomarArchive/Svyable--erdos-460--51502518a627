# Rectangular cross-prime reuse: a chronological obstruction

WRITTEN unconditional CRT construction; COMPUTATIONAL exact replay;
LEAN finite transport candidate (not yet certified).
This falsifies a prospective uniform cross-prime multiplicity bound,
not the full Erdős 460 conjecture.

## Exact statement

Let M >= 2 be any prescribed finite anchor wheel, K >= 1 and J > M.
For any Y, R, N there is an endpoint n >= N divisible by M, distinct
prime labels q_0,...,q_(J-1) > max(Y,J) coprime to M, distinct target
primes p_0,...,p_(K-1) > R max(q_j), and an integer 1 < r < min(p_i)
such that, writing d_ij = r+j p_i and D=max_i(r+J p_i):

* D^2 < n and the actual strict anchored greedy scan selects offset 1;
* every q_j is acquired at 1;
* for every i, the first J occurrences of p_i are exactly d_ij
  for 0 <= j < J, all rejected by q_j, with p_i unacquired before
  r+J p_i;
* for every j divisible by M in that range, ALL d_ij are genuinely
  anchor-eligible (gcd(n,d_ij)=1), and coprime to M as marks;
* the j=M column has K distinct offsets and shares its one blocker
  q_M. More generally each nonzero column has K distinct offsets.
  Distinct blocker labels are used within every row.

In particular the largest cross-p multiplicity is unbounded even with
all first-J occurrences delayed, actual chronological owners, a
prescribed finite wheel and arbitrarily separated prime scales.
If M contains every prime <=Y, the eligible marks have no prime factor
<=Y. The statement does not enforce a quantitative relation between
Y, log n, and the first-hit cutoff, or n equal to an exact primorial.

## Proof (written)

Choose distinct primes q_j > max(Y,J) not dividing M (Euclid).
Let W=M product_j q_j. Infinitely many primes are coprime to W, so one
unit residue t modulo W contains infinitely many primes. Define r by
CRT from r=1 mod M and r=1-j*t mod q_j for all j. Its representative
0<=r<W satisfies r>1: it cannot be 0 mod M, and the j=1 condition
excludes r=1 because t is a unit modulo q_1.

Choose K distinct primes p_i=t mod W larger than r,J,R max(q_j),W.
Prescribe n=0 mod M, n=1 mod every q_j, and n=r mod every p_i.
For each prime dividing any d_ij coprime to M and not already used
as a modulus, add n=1 modulo that prime. All constraints are compatible.
In fact an old q_j has residue 1; an old p_i has residue r nonzero
modulo p_i; the factors of M cannot divide a wheel-eligible d_ij.
Thus for all wheel-eligible slots, no prime divides both n and d_ij.
Every j multiple of M is wheel-eligible since d_ij=1 mod M.
Choose the CRT lift arbitrarily large, in particular n>=N and D^2<n.

Offset 1 is selected, because gcd(n,n-1)=1. Each q_j divides n-1.
By construction d_ij=1 mod q_j, hence q_j divides n-d_ij; the earlier
selected offset 1 rejects it. Each p_i divides n-d_ij as n=r mod p_i.
Conversely if p_i divides n-d with 0<=d<r+J p_i, then d=r mod p_i;
since 0<r<p_i, d is exactly one of the first J listed slots. They are
all rejected, including the anchor-ineligible ones, so the true p_i
owner cannot precede the cutoff. This establishes chronology rather
than an arbitrary feasible assignment. The designated q labels are
distinct within a row; indeed q_k cannot divide d_ij-1 for k!=j
since it would divide (j-k)*p_i and 0<|j-k|<J<q_k.
For fixed j>0, distinct p_i give distinct d_ij.

Optional stronger same-block version (WRITTEN analytic input):
divergence of prime reciprocals implies unbounded prime counts in
dyadic blocks at arbitrarily large scales (otherwise the reciprocal
sum converges geometrically). Pigeonhole a block into the finitely
many unit residues modulo W and choose K primes in one class. Select
r after choosing that class. The CRT and chronology proof is unchanged.

## Reproducible witness

M=6, q=(5,7,11), p=(2309,9239,11549), r=751,
n=3204931641578721616252465776, D=35398.
All nine slots are rejected, six are anchor-eligible, and the three
distinct j=2 offsets 5369,19229,23849 share q=11 at owner 1.
(The finite example need not obey J>M; its eligible column is j=2.)
Direct GCD replay also checks K=8 with M=2,J=3:
n=391184363539221009086980268375493380829786630203176,
D=8344, 24 rejected slots, 16 eligible, 8 distinct eligible j=2 rows.
Run python3 research/rectangular-reuse/replay.py and python3 -O ...
The tests compare actual scans against all stipulated incidences.

## Exact remaining implication

PR #136 (ccc2fe741ffd40001bfb87c0e79333584e4654d0) isolates distinct
smaller q labels per high target p at a single exact primorial.
The CRT wall here excludes a universal bounded cross-p multiplicity
based solely on the chronological first-hit constraints, separation
of prime labels, or an arbitrary fixed finite wheel. It does not
contradict the quantitative high-block hypotheses of #136. Any
successful aggregate capacity theorem must exploit exact primorial
arithmetic, quantitative height relative to the window, or additional
distribution constraints. Neither a bounded full-weight sequence nor
pointwise divergence is established.

Lean imports the actual merged AcquisitionFixedPoint.Greedy and owner,
and proves the rectangular transport given its arithmetic hypotheses,
not CRT existence or the same-block prime distribution step. The
six new declarations have no proof holes or custom axioms in source;
exact-head kernel and transitive standard-axiom certification required.
