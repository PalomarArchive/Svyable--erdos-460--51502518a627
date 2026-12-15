# The primorial middle and the cost of explaining rejections

Written proof candidate, with separate finite Lean statements and two
integer scans. No resolution or priority claim.

## Target and conventions

Write n = P(Y) for the product of primes through the natural number Y,
D = floor(sqrt(n-1)), and B for the increasing offsets 1 <= a < n
accepted with initial offset zero. A new mark n-a must be coprime to n
and to every earlier accepted mark. Put

    M(Y) = sum_{a in B, Y<a<=D} 1/a.

The target is existence of a finite C such that for every K there is
Y >= K with M(Y) <= C. Its negation is M(Y) tending to infinity.
Natural Y suffice since neither P nor the integer lower cutoff changes
between successive integers. See Middle.lean for the exact proposition.
By Escape.md, offsets 2 through Y contribute zero, and the range from
sqrt(n) costs O(1) uniformly. Thus the target is equivalent to a
bounded subsequence of full strict sums **on primorials**. Its negation
would not settle the all-input divergence question.

In [Erdős 1977, printed p.64, scan p.22](https://www.renyi.hu/~p_erdos/1977-27.pdf#page=22)
the initial offset is 0 and the index condition includes 0. There is
no explicit upper cutoff in the displayed sum. We take the increasing
greedy interpretation and the strict truncation requested here.
[Chojecki v2, §§1–3 and 6](https://www.ulam.ai/research/erdos-460-v2.pdf)
also discusses the other convention attributed to Erdős–Graham 1980
(the latter text was not independently inspected). The exact shift in
Escape.md applies to full weights at **different** endpoints. It does
not move the same primorial to itself. Prime insertion above n,
a high limsup, density one, or the proper-only corollary of
[Eric Li's average theorem](https://arxiv.org/abs/2606.17955) cannot
decide this target. No averaging in n is used below.

## A lower bound on distinct witnesses

For every rejected d <= D pick **any one** prime p dividing n-d and
an earlier accepted n-a (allow a=0). Hence p divides d-a and p <= d.
A positive owner a for a given p is unique by pairwise coprimality.
Only a=0, a=1 or Y<a<d is possible. Repeated uses of p count once.

**Claim.** For every such assignment, the distinct assigned primes with
middle owners have reciprocal sum comparable to log Y as Y grows.
Even restricting to witnesses satisfying

    p / Y^2 <= a < d <= p^((log_2 log_2 p)^4)

leaves a sum at least c log Y for some absolute c>0. Here log_2 is
base two. If a prime occurs several times, one qualifying use suffices.
This is a necessary cost of the rejections. The cost is paid in 1/p,
whereas the target counts 1/a once per owner.

### Prefix covering lemma

Use natural logs unless marked otherwise. Let L be a large integer,
K=floor(L (log L)^4). For **each** k in [L,K], suppose all but at
most C 2^k/k integers in [1,2^k] are covered by one fixed residue
per prime p <= 2^k. Use the same family R and residues throughout:
at prefix k only its primes <= 2^k are available. Then

    sum_{p in R, 2^L < p <= 2^K} 1/p >= c log(K/L)

for large enough L depending on C. This simultaneous-prefix
hypothesis matters. A single cover at 2^K need not restrict to such
covers. In particular this does not solve the unrestricted prime
cover problem [#1200](https://erdosproblems.ai/wiki/research/leads/bounded_cost_prime_covers).

**Sieve input.** Write V(i)=product_{p in R, p<=2^i}(1-1/p), V(0)=1.
There is a fixed small delta in (0,1/4) such that sifting an interval
of 2^j integers by this family through 2^floor(delta j) leaves
between c0 and C0 times 2^j V(floor(delta j)) for all large j.
The upper bound extends to all j>=0 by enlarging C0. This holds also
with arbitrary choices of the single residues. Indeed, use the
[fundamental lemma, Ford notes, Thm 3.6](https://ford126.web.illinois.edu/sieve2023.pdf#page=38)
with density 1/p on the family and zero elsewhere. The dimension-one
product condition follows from Mertens for all primes. CRT gives
remainder at most 1 per squarefree modulus. Level floor(2^(j/2))
makes the total error O(2^(j/2)), negligible since V(i) >> 1/(i+1).
Choose delta sufficiently small for relative sieve error below 1/2.
All constants below can depend on this fixed delta.

**Record argument.** Set F(i)=-log V(i). Choose 0<alpha<=1/4
sufficiently small, independently of L. Minimize F(k)-alpha log k
over integer L<=k<=K. For every L<=i<=k,

    F(k)-F(i) <= alpha log(k/i).                         (1)

We show k < L (log L)^2. Suppose otherwise. Put h=floor(delta k),
so h>=L. Sift the prefix through 2^h. At least c0 2^k V(h) survive.
Each survivor is an exception or lies in a class for a prime in
(2^(i-1),2^i], h<i<=k. That class has at most 2^(k-i+1) positions.
In progression coordinates every sieving prime through 2^h still
removes one residue since it differs from p. Pad the interval of
coordinates to 2^j, j=k-i+1. The upper sieve through 2^floor(delta j)
is valid since j<=k. Divide by 2^k V(h) to get

    c0 <= C/(k V(h)) +
          C0 sum_{i=h+1}^k w_i V(floor(delta j))/V(h),   (2)

where w_i sums 1/p over R in that dyadic block. By (1) and Mertens,
1/V(h) <= 1/V(k) << L (k/L)^alpha, so the exception term is o(1).
For 1<=J<=k-h the last J blocks have total weight at most

    F(k)-F(k-J) <= alpha log(k/(k-J)) << alpha J/k.

For j>=ceil(L/delta), (1) bounds the product ratio in (2) by
O((k/j)^alpha). For smaller j use Mertens on the part below L
and (1) above it to get O((k/L)^alpha L/j). Group j by
2^r <= j < 2^(r+1), splitting at the threshold as needed. The first
range contributes at most a constant times

    alpha sum_{2^r<=k} (2^r/k)^(1-alpha) = O(alpha).

The second contributes O(alpha (L/k)^(1-alpha) log(2L)) = o(1).
Constants are uniform for alpha<=1/4. Choosing alpha small contradicts
(2) for large L. Thus k < L (log L)^2. Minimality against K gives

    F(K)-F(L) >= F(K)-F(k) >= alpha log(K/k)
              >= (alpha/3) log(K/L)

for sufficiently large L. Since -log(1-1/p)<=2/p this proves the lemma.

### Applying the lemma to actual rejections

Start L=ceil(log_2 Y). While 2^K<=D, apply the lemma and replace L
by K. Within each step take R to be the primes actually assigned
through d<=2^K, with residue n mod p. Every rejected d<=2^k has
its assigned prime <=d<=2^k. The exceptions are contained in the
selected offsets. They number O(2^k/k) by the uniform interval
argument of Escape.md applied to the entire prefix of length 2^k
(charge factors <=floor(2^(k/5)), sieve the rest). This works at
every k regardless of M(Y).

The prime ranges are disjoint. If L* is the final L, the sum of
log(K/L) telescopes to log(L*/ceil(log_2 Y)). By Chebyshev's bounds
log D is comparable to Y. The stopping rule gives L* >> Y/(log Y)^4,
so this sum is comparable to log Y. Each counted p>2^L is >Y and
has an assigned use d<=2^K<=p^((log_2 log_2 p)^4). It cannot belong
to the anchor. The owner 1 contributes at most log n/(Y log Y)
since its distinct primes divide n-1. For each middle a, primes
p>aY^2 dividing n-a contribute at most log n/(aY^2 log Y).
Summing costs o(1) by M(Y)=O(log Y) from Escape.md. This proves
the lower bound. Mertens through D gives the upper bound.

## What a bounded subsequence would force

Write H_a for the qualifying distinct reciprocal-prime mass at owner a.
For any T>0,

    c log Y <= sum_a H_a <= T M(Y) + sum_a max(H_a-T/a,0).

In particular if M(Y)<=C along a sequence then, on it, at least
(c/2) log Y of the prime weight comes from owners with a H_a
at least c log Y/(2(C+1)). Such owners either have at least
sqrt(c log Y/(2(C+1))) qualifying primes or some qualifying p
with a/p at least that size. This applies even if each rejection
chooses its witness adversarially. The alternatives concern owner
multiplicity and delay. Dividing prime mass by a constant without
handling both would be invalid.

A sufficient next lemma to **falsify** the proposed bounded sequence:
for every large Y some witness assignment satisfies

    sum_{Y<a<=D, a selected} max(H_a - sqrt(log Y)/a, 0) = o(log Y)

uniformly as Y tends to infinity. That would give M(Y) >> sqrt(log Y).
This is stronger than needed and unproved. More generally any
T(Y)=o(log Y), T(Y)>0, with the same excess estimate works.
Conversely large excess alone cannot certify a bounded sequence.

PR #10 uses relaxed rough numbers and a height budget. Here the
additional constraint is a lower bound for distinct assigned primes
over simultaneous prefixes, obtained by sifting with those primes
themselves. The height estimate is reused only to discard early owners.
The fundamental lemma, Mertens estimates and height argument are
standard inputs. No exhaustive literature or originality claim.

## Replay and scope

From the repository root:

    g++ -O3 -std=c++17 research/middle.cpp -o /tmp/middle
    /tmp/middle > /tmp/middle.csv
    diff -u research/middle.csv /tmp/middle.csv
    g++ -O3 -std=c++17 research/verify_middle.cpp -o /tmp/check
    /tmp/check < /tmp/middle.csv
    lake build Finite
    lake env lean research/Middle.lean

The CSV gives D, selected middle count, and enclosing integer sums
in units 10^-12 (round every reciprocal down and up). The m columns
are M. For anchor-eligible rejections the first scan assigns the
least previously used prime. The h columns count distinct assigned
prime reciprocals at middle owners before size restrictions, and
one counts those at offset 1. Even offsets are anchor-blocked.
An odd prime recurring on odd offsets has spacing 2p. The first
scan schedules only possible repeated hits and tests by direct gcd
through Y=23. The second materializes all prime hits through D,
crosses off future offsets, checks counts and both M endpoints, and
classifies rough and proper marks. It does not verify h or one.
All runs are finite. Y=47 uses n=614889782588491410, D=784149081.
The programs target only the hardcoded list and use 64-bit sums.

Middle.lean states the target without asserting it. Its proof scope
is the rejection witness, owner uniqueness, finite excess inequality and
the K² bound for at most K primes per owner with a <= Kp.
The prefix sieve theorem and its application above are written only.
