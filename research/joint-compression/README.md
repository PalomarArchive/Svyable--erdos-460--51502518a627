# Same-endpoint two-reservoir compression and all-input delay bound

Base main f1f50e81bb4cd59aa74103974ea60395b4770859, strict anchored
Erdos #460. Read PR #95 at 6d2092fe852ffd33aee3d72bb7a6f36e20c86c02,
#43 at 82acd0e2fa29b1be0364152957af6201ddd0c2ab, #106 at
f4cee04e752aab98f04ff7adf2ae773e7f41b547, #107 at
7e0ecb6f8935f62efc11b68c5c69404910bf72a4, #108 at
ddf3e297704b641e64fc9b1d5ebd403a0ceec072, and #122 at
5b675c136e17baf956dd2b83e941c60b3bca85b7.
No branch overwritten, no upstream or Palomar submission.

**Status:** kernel-checked finite concentration and common-endpoint
height core; new written analytic consequence of the two existing
written sieve inputs; finite exact proxy search. The joint asymptotic
flip remains open. Do not classify a residue-cover height as a
contradiction merely because it is larger than n.

## 1. Exact same-n specification

n>1, offsets 0<a<n, anchor 0 uncharged. Let B be the actual greedy
selection, tau(p) the unique acquisition offset (sentinel n if absent).
Write X=log n, s=log X, W=X^(2/3)s^(2/3),
L=ceil(exp(2W)), F=floor X, D=floor(sqrt(n-1)).
For large n, L^2<D and F>=1. Deep means every prime dividing n-a
exceeds F*a (the unit has no prime factors).

    low(n)  = sum_{a in B, 1<=a<L} 1/a
    deep(n) = sum_{L<=a<=D, Deep(n,F,a)} 1/a
    joint(n) = low(n)+deep(n).

This is the actual asymptotic split of #95, not the n^(1/4) finite
proxy. The #106 finite reduction and #95 written upper-fringe estimate,
plus the uniform fixed-power tail bound, identify full divergence
with uniform joint divergence. For exact primorials, subtract the
constant 1 from low if pricing only Y<a<L. No transfer of rough/proper
labels between the two conventions is used.

For every rejected offset d<=D select ANY earlier-owned witness prime
p, including anchor-owned primes. Then p divides n-d and tau(p)<d,
so p divides d-tau(p) and p<=d. Count distinct p once. All formulas
below concern this SAME assignment and SAME endpoint n.

## 2. New simultaneous inactive-label supply

The following uses the simultaneous-prefix covering lemma in #43
Middle.md and the uniform selection count O(t/log t) from Escape.md.
Both are written analytic inputs, not imported Lean facts.

For a fixed dyadic prefix 2^k, every rejection through it has an
assigned prime <=2^k with the residue n mod p. Exceptions are selected
offsets only. Their count is O(2^k/k) uniformly over n: charge
marks with a prime <=2^(k/5) injectively to that prime; sift the
remaining marks in the translated interval by the classical
upper-bound sieve. Thus #43's covering lemma applies with precisely
the same residue family on every intermediate prefix, not just
one terminal cover.

Apply the lemma in disjoint stages k->floor(k(log k)^4) until the
stage would exceed a chosen final prefix. In each stage use all
labels assigned through that stage's terminal prefix. The prime
ranges of the stages are disjoint. The last reached k* is at least
a constant times the final dyadic index divided by its log^4.
The lower bounds telescope as c log(k*/k_start).

Run this twice:
* lower: start k_start=ceil(log_2(X^2)), stop before 2^k>=L;
* upper: start k_start=ceil(log_2(L^2)), stop before 2^k>D.

For the lower run log(k*/k_start)=(2/3+o(1))s; for the upper
run it is (1/3+o(1))s. Hence each gives distinct prime harmonic
mass >=c s, with a fixed absolute c>0 (decrease c to handle both).
Their labels satisfy respectively X^2<p<L and L^2<p<=D.
Their uses satisfy d<L and d<=D respectively.

Remove anchor-owned labels. The reciprocal sum of distinct prime
divisors p>R of n is <=X/(R log R), from their product dividing n.
Thus the loss is o(1) in each run. Every remaining label is inactive
at the anchor, i.e. p does not divide n, and has a genuine positive
selected owner. This is NOT a claim that it stays unacquired.

Let Q_low denote the retained lower label set. Every p in Q_low
has 0<tau(p)<L. To make the upper set disjoint also in OWNERS, use
the next estimate. No bound on low or deep is used yet.

## 3. New all-input variable-tariff early-acquisition exclusion

This extends the scope of the primorial-only delay argument in #108.
We use the two-variable arithmetic-cell estimate (4) of #95
UpperBand.md, not an inversion of its upper-bound sieve.

For a dyadic prime bin (P,2P], write u=log P. Retain bins
meeting L^2<p<=D. Let G=X^2 and
J(P)=floor(u^3/(X^2 sqrt(s))). For large n,
u>=2 log L-O(1), J(P)>=1, and J(P)<=X^2.
Claim, uniformly in **every** endpoint n and every admissible
positive set of marks in the strict prefix:

    sum_{L^2<p<=D, p has a positive owner a<=J(P)p} 1/p
       = O(sqrt(s)) = o(s).                           (A)

Here a(p) is defined only when p divides a selected mark; no
assumption about whether all p acquire by D.

First discard factor-separated labels: at an owner a let q be
the least prime of n-a. If p>G*q and P<p<=2P, then q<2P/G.
Different selected owners have distinct least factors. The prime
count upper bound gives O(P/(G*u)) such owners. Each owner has at
most X/u distinct primes in the bin, since their product divides
n-a<n. After dividing by P, their bin mass is O(X/(G*u^2)).
Summed over the dyadic bins this is O(X/(G log L))=o(1).
The unit has no owned prime, so it creates no exceptional case.

For the rest q>=p/G. Write j=floor(a/p) and k=(n-a)/p.
The exact cell identity is

    k=floor(n/p)-j,    0<=j<=J(P).

Every prime divisor of k is >=q. Take
Z=exp(eta*u^3/X^2) with eta the sufficiently small fixed constant
in #95 (4). Uniformly for u<=X/2 and u>=2 log L-O(1),
Z<p/G for sufficiently large n. Hence k has no prime divisor <=Z.
Use #95 (4) with the entire fractional interval [0,1) (length 1),
for each j. Its hypotheses u>=W-log 2, P<=sqrt(n), j<=X^2
hold. In particular this use does NOT require a lower bound on
a/p, or that p is the least prime: the separate factor-separation
estimate justified the cofactor cutoff. The count of primes in
one slot is O(P/(u log Z)), including the possibility k=1.
No independence between slots is assumed.

Taking the union over j=0,...,J(P), the reciprocal mass in this
bin is

    O((J(P)+1)/(u log Z))
      = O(1/(u sqrt(s)) + X^2/u^4).

Summing over the dyadic u grid from 2 log L-O(1) to X/2 gives
O(sqrt(s)+X^2/(log L)^3)=O(sqrt(s)), proving (A).

This argument counts all actual acquired labels, not only the
least-blocker assignment, and uses actual pairwise coprimality
only to remove factor-separated labels. It has no primorial
restriction and no averaging over n. It uses #95's written
discrepancy/upper Selberg estimate, whose complete analytic proof
is not independently kernel-certified here.

## 4. Two compressed reservoirs at every large n

Delete the labels of (A) from the upper supply in section 2.
Let Q_late be the remaining distinct labels. We obtain

    sum_{p in Q_low} 1/p >= c s,
    sum_{p in Q_late} 1/p >= c' s,

where every p in Q_late satisfies tau(p)>J(P)p>=p>L^2.
Thus all such owners are selected offsets above L and **proper**
(least factor <=p<=tau(p)), not just non-deep. In particular
their set A_late has reciprocal weight O(1/s) by #95 (1) with
F=1. This last bound holds regardless of joint(n).

The sets Q_low and Q_late are disjoint in both prime labels and
actual owner times; none is anchor-owned. Put
M_low=prod_{p in Q_low}p, M_late=prod_{p in Q_late}p.
Both actual owner signatures have the same integer representative n:

    n == tau(p) mod p.

The exact height identities are divisibilities, not just inequalities:

    M_low | prod_{a in A_low}(n-a),
    M_late | prod_{a in A_late}(n-a),

where each owner is included once. Since all labels in the lower
set exceed X^2 and all upper labels exceed L^2,

    log M_low  >= c X^2 (log X^2) s,
    log M_late >= c' L^2 (log L^2) s.

Both exceed B log n for every fixed B for sufficiently large n.
The least CRT representative is exactly n once the modulus exceeds
n. In particular simultaneous large-modulus compression is **necessary
at every large input**, given the two written sieve results, not a
contradiction on a hypothetical bounded sequence. Each associated
owner set must have cardinal at least log M/X, by its exact product
budget. That cardinal lower bound does not imply a divergent
reciprocal cost because the owners may be late.

On a bounded-joint sequence, the same endpoint has A_low of bounded
weight, A_late of vanishing weight, and bounded deep forced weight.
The latter cannot be charged to the upper late reservoir. A proof
that merely bounds inactive-prime counts or forces a superpolynomial
CRT modulus, or uses a small-excess estimate, therefore cannot finish
this route. The analytic statement above makes the obstruction more
specific, not a positive resolution.

## 5. Decisive remaining conditional sieve inequality

The exact same-sequence positive target is a lower sieve/prime-AP
estimate on the genuinely thin first-hit region, *conditional on the
actual lower prefix being small*. For fixed C and n with low(n)<=C,
write r_p=n mod p and k_p=floor(n/p). The desired estimate is

    sum_{p prime, L<=r_p<=D, F*r_p<p,
                     k_p=1 or P^-(k_p)>=p} 1/r_p -> infinity

uniformly on that set of inputs as n->infinity.

The summation equals deep(n) exactly: if a is deep, the least
prime p of n-a exceeds F*a>=a, so a=r_p and k_p has least
factor >=p, or is the unit. Conversely these conditions force
deep and p is its unique least factor. Thus this isolates the
needed **weighted** thin-residue/cofactor lower estimate; (A)
cannot be reversed to provide it, since it prices 1/p and not
1/r_p. If the lower-small set is finite, lower alone suffices.
The same inequality with upper bound C on an unbounded explicit
family of lower-small endpoints would refute the original conjecture
only after the #95 upper error and bounded tail are applied.
Neither estimate is proved here.

Potential next attack: condition the thin-residue sieve on the
actual lower label signature, rather than on independent uniform
residues. A modulus-only argument is falsified below. A lower
sieve at p (near the parity barrier) cannot be substituted for
the upper cutoff Z used in (A). PR122's per-owner wheel restriction
below the cubic cutoff may constrain lower labels but has not yet
given the required cross-band conditional lower bound.

## 6. Lean and independent finite proxy minima

JointCompression.lean imports the actual merged AcquisitionFixedPoint
and WeightedReuse; no parallel greedy definition. Ledger coverage,
synchrony, incidence, unique acquisition, strict cutoff and anchor
transport cross the bridge through these imported proofs.
New audited finite statements cover actual bounded rejection labels,
two-reservoir separation, the non-least-factor cofactor cell,
owner fibre product and power budget, modulus divisibility,
synchronized signature uniqueness, retained mass, deep forcing,
proper upper ownership, and exact joint partition with arbitrary
nonnegative integer weights (use a common multiple of all offsets
to recover exact reciprocals). The analytic estimates remain written.

The Python scan uses one fixed least-blocker assignment, calculates
the actual greedy, lower, deep, fringe and label sets at each same
endpoint; it verifies product divisibility per owner, incremental
CRT, and the exact joint decomposition using Fraction. It is not
an analytic model. The scan tests sparse windows around exact
primorials, plus multiples, with proxy L=max(4Y+1,floor(sqrt D)+1)
capped at D+1, F=bit_length(n), Plo=2, Phi=2L, J=1.
These parameters are deliberately NOT the asymptotic #95 parameters.
The objective omits the constant selected offset 1. Minima are exact
Fraction comparisons; printed decimal displays are rounded.

There are 798 direct gcd controls at n=3..800, 83 candidate endpoints
across five proxy scales, including independent direct gcd verification
of the first simultaneous-compression falsifier. At n=6469693228,
L=284,F=33, the lower modulus has 37 bits and upper modulus 5190 bits,
both greater than n (33 bits). The incremental CRT representative is
n for both; both actual distinct owner-product budgets pass. This
explicitly kills the finite inference "two super-height moduli cannot
compress to one genuine greedy endpoint". It is not a bounded
asymptotic sequence. The exact joint proxy minima are in replay.log.

Reproduce:

    bash research/joint-compression/check.sh
    python3 -O research/joint-compression/replay.py

Lean 4.36.0, no admissions, standard axioms only. Exact-head CI is
separate. No new Mathlib full Lake build or external referee review.
No novelty claim. The final uniform joint inequality or an explicit
bounded same-sequence remains OPEN.
