# Middle-band gate: actual-owner load obstruction and mesoscopic localization

Research only; no solution, priority claim, Palomar submission or merge.
Pinned base: 2dd20eeff17a6455433680dd3c74eb99b758ef57 (Lean 4.36.0).
PR #43 requested pin 4615315803303240d40ed0b18f5d8ad61520fbdc;
observed live head 72e67ff67ed28a400afadac8103fb898c4b7a89d.
The Escape.md, EscapeCore.lean, escape.py, middle.cpp and middle.csv blob
IDs match at both revisions. The live head changes Middle.lean and adds
Middle.md and verify_middle.cpp. In particular Middle.md is NOT at the
requested pin. Read the new written prefix-cover argument at the live
immutable SHA; do not attribute it to the earlier pin.
PR #44 live head matched 4f6aea1b7b177bd998f472df5226fff229e75773.
Its bracket is for the profinite model, not a pointwise bound for this
progression. No covariance conclusion is imported.

## Exact target and shell wall

B(n) is the increasing greedy offset set for marks n-a with 1<=a<n,
anchored by n. Greedy eligibility requires gcd(a,n)=1 and coprimality
with every earlier accepted mark. Put D=floor(sqrt(n-1)), n=P(Y),
M(Y)=sum_{a in B(n), Y<a<=D}1/a. The negative lane requires
exists C<infinity forall K exists integer Y>=K with M(Y)<=C.
The all-input positive lane requires forall C exists n0 forall n>=n0,
sum_{a in B(n)}1/a>C. By the written shift in #43, it also suffices
for the unanchored convention at shifted endpoints; labels are not
transported. The prefix through Y weighs 1 for sufficiently large Y;
the tail a>=sqrt(n) is O(1) by the written uniform sieve bound.
A primorial lower bound alone cannot settle the all-input lane.

Pricing blocks (Y^j,Y^(j+1)] by #43's dyadic O(1/log A) bound gives
O(1/j), uniformly for integer j>=1, Y>=2 (sum over the dyadic indices
between j log_2 Y and (j+1) log_2 Y, with at most two partial blocks).
Hence the first J complete/clipped blocks cost O(1+log J), not a
summable bound as J grows. The fixed-power tail a>=n^theta costs
O_theta(1), but the remaining Y<a<n^theta has O(log Y) upper bound,
using log n comparable to Y. These estimates do NOT falsify bounded
actual middle mass. They kill only the deduction of a uniform bound
from summing these shell budgets with no additional savings.

For n=P(Y), anchor eligibility is exactly the condition that every
prime factor of a exceeds Y (also a=1). For any multiple of P(Y) it
is necessary, not sufficient. Up to Y^2, eligible a>1 are primes;
through Y^3 they are primes or products of two primes >Y (with
multiplicity), and through Y^4 at most three factors >Y. The first
block has weight at most sum_{Y<p<=Y^2}1/p=log 2+o(1), by Mertens.
The same classification is not an acceptance test.

## Second-window classification and incompatible joint masks (written)

Let n be even, q the least prime not dividing n, n>3q. Then q>=3,
all eligible offsets are odd, all eligible 1<a<3q are prime since
q^2>=3q, and any prime r sharing two eligible marks is >=q.
If b<a<3q are eligible and an earlier accepted b blocks a by r,
then a-b is an even positive multiple of the odd r. It must equal
2r: the next even multiple is 4r>=4q. Hence b<q and b=1.
Conversely if a is eligible and a=2r+1 with r prime >=q dividing
n-1 then it is blocked by 1, which always survives. Thus:
* all anchor-eligible primes q<=p<2q survive;
* for 2q<p<3q, an anchor-eligible prime p survives iff there is
  no prime r>=q with p=2r+1 and r|(n-1).
* At a=2q+1 the only possible such r is q. At the upper endpoint
  3q, if q>3 it is anchor-blocked, while q=3 gives a=9, which
  survives: the only new possible witness (b,r)=(3,3) cannot
  divide n-3, since 3 does not divide n.

Write P={eligible primes q<=p<2q}, m=# proper offsets in P (a
prime factor of n-p is <=p), S=# eligible rejected prime offsets
2q<p<3q. Choose one proper witness r for each proper p. Necessarily
q<=r<p, since no prime <=q-1 can divide an eligible mark, and r=p
would contradict eligibility. Hence r in P minus its largest
member. The r choices are distinct by pairwise coprimality, and
disjoint from the S second-window blocking primes: those divide
n-1, while proper witnesses divide distinct accepted marks.
The S blocking primes are distinct and belong to P. This proves
m+S<=|P| and, sharper, m+S_nonlast<=|P|-1, where S_nonlast counts
those with r<max P. In particular an all-proper-after-q first
window precludes any second-window suppression by a nonlast r.
Qualitative location/label masks cannot be extended independently.

Individually every subset of the safe-prime targets p=2r+1 in
(2q,3q), r>=q prime, can be suppressed by CRT while keeping all
prime offsets [q,3q) anchor-eligible: set n=0 mod each prime <q;
for r producing a chosen target use n=1 mod r; for the other
primes in [q,3q] use n=2 mod r. These are compatible because
r in [q,3q/2) identifies a single target. Lift n to any sufficiently
large positive representative. This does NOT preserve an arbitrary
first-window proper mask and does not give a growing-band result.

## Exact owner-union identity and a killed uniform charging route

For any n and finite strict cutoff D, E={1<=a<=D:gcd(a,n)=1}.
For each accepted offset b<=D let
F_b={a in E:b<a<=D, gcd(n-a,n-b)>1}.
Every prime p dividing n belongs to anchor 0. Every prime p<n
not dividing n has a unique positive owner: if not used earlier,
the mark p at offset n-p must survive. Up to D only owners already
acquired can block. Each F_b is exactly the union over prime
divisors r of n-b of the progression a=b+tr (t>=1), clipped to E
and D. Greediness gives E minus B(n) = union_b F_b (within cutoff).
The exact weighted union is not the sum of weighted fibers: the
difference is sum over rejected eligible a of (multiplicity(a)-1)/a,
counting distinct owners. At n=146, D=12, a=11, both b=1 and b=5
block via 5 and 3 respectively. Exact union-bound excess is 1/11.

**No-go theorem (raw harmonic load; written).** For every integer
Y>=2 and every C>0 there is an even n divisible by P(Y), with
q=least prime>Y also the least prime not dividing n, such that
q is an actual selected middle owner and

    q * sum_{a in F_q, Y<a<=floor(sqrt(n-1))} 1/a > C.

In fact fix q=next prime above Y, choose any prime r>q, and let
n0=P(Y)*c with n0>q, n0=q mod r and q not dividing c. Such c
exists by CRT (P(Y) invertible mod r). Set t=1+qr and n_j=n0*t^j.
For j>=1, all n_j have the same prime support as n1, are multiples
of P(Y), are not divisible by q, and are congruent to q mod r.
Offset q is accepted: every offset 2..q-1 is anchor-blocked; any
shared factor with mark n_j-1 would divide q-1 and hence n_j,
impossible. Prime r belongs to q (not anchor or 1).
Let L=r*n1. Every a=q+Lk for integer k>=1 is anchor-eligible:
a=q mod n1, and n1 and n_j have identical prime support not
containing q. Also a=q mod r, hence r divides n_j-a. Thus all
these a<sqrt(n_j) are rejected and are in F_q. The number K_j of
such offsets tends to infinity as j grows. Since q<L, their
weight is at least (1/L) sum_{k=1..K_j} 1/(k+1), unbounded.
Explicit fixed-Y example: n_j=2*5^(6j+1), Y=2, q=3, r=7,
a=3+70k. The same quantified construction lets Y grow, choosing
j(Y) large enough that C=Y, so the uniform multiple fails even
on an unbounded sequence with a growing primorial anchor prefix.

This kills a uniform per-owner constant for the FULL anchor-eligible
raw rejection mass on arbitrary primorial multiples (and all n).
It does NOT kill a restricted charge to rough cofactors, a chosen
witness assignment, the distinct reciprocal-prime statistic H_a,
or a bound restricted to n=P(Y). It is NOT a bounded-W sequence.
No unique-blocker assumption is used. Anchor costs are removed
before evaluating F_q. This is precisely the limitation of raw
load charging, not of the signed or optimized dual.

## Sharper live obstruction: localization of the actual assigned prime mass

Conditional on the written prefix-cover theorem of PR #43 at
72e67ff67ed28a400afadac8103fb898c4b7a89d, every assignment of one
actual blocking prime to each rejected offset through D yields
sum_a H_a >= c0 log Y for some absolute c0>0 and large Y.
H_a counts DISTINCT assigned primes at selected middle owner a
having at least one assigned use d satisfying

    p/Y^2 <= a < d <= p^((log_2 log_2 p)^4).

All primes counted are >Y, <=D, and different owners have disjoint
prime sets. We do not certify the analytic prefix-cover theorem
here; take it explicitly as a premise. We can sharpen its conclusion.
Let L=log Y, J=exp(sqrt(L)), A0=Y^J, A1=exp(Y/J).
For large Y, A0<A1<D; log D comparable to Y by Chebyshev.
If a<=A0, then p<=aY^2<=Y^(J+2). By Mertens the sum of all such
distinct prime reciprocals is <=log(J+2)+O(1)=O(sqrt(L)).
If a>=A1, qualifying d>a implies
log p >= log(a)/(log_2 log_2 p)^4 >= Y/(C1 J L^4),
since p<=D<=exp(C2 Y). Mertens bounds all such prime reciprocals
by log J+4log L+O(1)=O(sqrt(L)+log L).
Both discarded portions are o(log Y), independently of W or the
witness assignment. Therefore uniformly over assignments,

    sum_{A0<a<A1} H_a >= c0 log Y - O(sqrt(log Y)+log log Y).

In particular neither the first growing batch of log-Y blocks nor
any fixed-power tail of owners can account for the required mass.
This is a localization of the *prime charge*, not an upper bound
on the actual selected harmonic mass of that batch.

Remaining precise sufficient positive-lane lemma, at primorials:
there exists a deterministic T(Y)>0 with T(Y)=o(log Y) such that
for every sufficiently large integer Y there is an actual witness
assignment with

    sum_{a in B(P(Y)), A0<a<A1} max(H_a - T(Y)/a,0) = o(log Y)

uniformly in Y. Equivalently the displayed excess divided by log Y
tends to 0 for a choice of assignment at each Y. Applying #43's
finite transfer inequality on this restricted set would force
M(Y) >= (c0+o(1))*log Y/T(Y) -> infinity. This would exclude a
bounded primorial subsequence only; it is not all-n divergence.
A stronger conditional statement uses T=sqrt(log Y), forcing a
sqrt(log Y) lower bound. The raw-load no-go above does not prove
or disprove this excess lemma. The negative lane still needs an
actual sequence with bounded M(Y); none constructed.

## Reproducibility and exact scope

From the repository root, pinned Lean 4.36.0:
  lean -DwarningAsError=true research/MiddleWindowGate.lean
  python3 -O research/middle-window-gate-check.py

Initial Lean run failed at core-only unknown tactic by_contra.
Repaired using by_cases. Strict standalone run then exit 0, audit:
  owner_progression_hit [propext, Quot.sound]
  odd_gap_even_quotient [propext, Classical.choice, Quot.sound]
  second_window_witness [propext, Classical.choice, Quot.sound]
  proper_witness_not_one [propext, Classical.choice, Quot.sound]
  joint_mask_budget [propext, Classical.choice, Quot.sound]
No sorryAx. These declarations prove the arithmetic witness and list
budget, not the whole written window theorem, CRT existence,
asymptotic no-go or mesoscopic localization. No full Lake build needed
for these standalone core-only declarations; no Mathlib imported.
Python exact run (with explicit raises under -O) exited 0:
2043 even windows, 13 primorial windows, 32 CRT masks;
900 growing-prefix progression hits, 3710 explicit-family hits;
first positive-owner overlap (146,12,11,[1,5],1/11).
GCD and independent small-prime scans agree in tested windows.
The progression tests certify membership/earlier owner for individual
hits only, not the entire sums on huge constructed starts.

Source scope: https://github.com/Svyable/erdos-460/pull/43 and /pull/44;
immutable Middle.md link:
https://github.com/Svyable/erdos-460/blob/72e67ff67ed28a400afadac8103fb898c4b7a89d/research/Middle.md
and base research/UnifiedOwnerCover.md, OwnerFactorLocalization.md.
No new audit of Chojecki or Li, no external submission, registry or
priority claim. No modifications of existing research branches.

During this run origin/main advanced independently through PR #44 and PR #45 (observed main 1110228). This branch remains based on the requested 2dd20ee pin; no merge performed by this burner.
