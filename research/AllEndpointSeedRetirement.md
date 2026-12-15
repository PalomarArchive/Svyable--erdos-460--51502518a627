# All-endpoint seed retirement and the cross-prime reuse gate

**Status:** PURE finite core (Lean 4.36.0, strict local exit 0);
WRITTEN analytic argument below, independent referee/kernel certification
of that analytic argument outstanding. Not a resolution, novelty claim,
or Palomar submission. Strict anchored scan includes offset 0; only
positive offsets < n have reciprocal weight. No primorial, parity, or
endpoint-density restriction. Input main pin
fcae422b4dbbc042f40161d34924b66c1bb3930b; AcquisitionFixedPoint.lean blob
8f72fe48981c6466fd41659726ad9fea33f56ea1. Analytic comparison: PR95
UpperBand.md at 6d2092fe852ffd33aee3d72bb7a6f36e20c86c02, PR97
5cdca730e9f1d04104b040d8ccf2a0539d477636 (cofactor moments), PR136
ccc2fe741ffd40001bfb87c0e79333584e4654d0 (primorial block scale gap).
These unmerged notes are mathematical inputs, not certified imports.
Classical inputs: PNT, Mertens, Erdos-Turan, dimension-one/two fundamental
lemma of sieve, and Suzuki Lemmas 3 and 7:
https://arxiv.org/html/1811.02556v2#S3 (32), (102)-(103).
The published statements were checked in their primary HTML.

## 1. Claim (written, uniform at every integer endpoint)

Let X=log n, fix A>=1, Z=X^A, J=floor((log X)^2),
R=floor(X^(1/4)), and F=ceil(X^5). Take every complete dyadic prime
block (P,2P] with u=log P>=4X^(7/8) and 2P<=n^(1/3).
Put H=2JP. Let tau(q) denote the actual acquisition offset of a prime
q, including tau(q)=0 iff q divides n, with sentinel n if unacquired.
For p in the block put
  d(p,j)=n mod p+j*p, c(p,j)=floor(n/p)-j, 0<=j<J.
Then for all sufficiently large n, outside a set of p of reciprocal
mass o(1/u), uniformly in P:

* p does not divide n and tau(p)>H.
* At least c_A log X of its slots have Pminus(c(p,j))>Z and
  gcd(c(p,j),n)=1.
* All actual earlier positive blocker labels at those slots satisfy
  Z<q<p/R; at least one such label exists at each slot. Choosing
  any one per slot gives distinct q's for this p.

This is a statement at EACH fixed n, including odd, prime, highly
composite and exact primorial n. It does not require the same q
to have different owners, nor injectivity across different p.
The candidate offsets satisfy 0<d<H<sqrt(n) when p does not divide n
and n is large. No strict cutoff is changed.

**Additional uniform cross-prime incidence bound.** There is an
absolute kappa>0 such that, with
  B(P)=exp(kappa*u^3/X^2),
each prime Z<q<=B(P) and each j<J has
  sum_{P<p<=2P, p prime, q|c(p,j), Pminus(c(p,j))>Z} 1/p
      << 1/(q*u*log Z).                                      (1)
In particular actual incidences with tau(q)<d(p,j) have mass
  I(q) << (J-floor(tau(q)/(2P)))_+/(q*u*log Z).               (2)
This removes the factor-count loss for these moduli, before any
aggregate cross-prime reuse assumption. At larger q the present
argument has only the elementary row-product/progression budget.

## 2. Proof of the new small-modulus bound (written)

Write s=u^3/X^2. For a possible prime variable b in (P,2P],
consider d|b with d<=P^(1/5), and the congruences
  q | floor(n/b)-j, e | floor(n/b)-j,
where e is squarefree with all prime factors <=Z and e<=Z^2.
Because q>Z, these are equivalent to a single class modulo qe.
Substitute b=dv. The condition is that frac(n/(dqe v)) lies
in a fixed half-open interval of length 1/(qe). Erdos-Turan at
height floor(exp(s)) and Suzuki Lemma 3 give
  count = P/(dqe) + O((P/d)*exp(-beta*s)),
with absolute beta>0, uniformly in q<=exp(kappa*s), e,d,j.
Indeed log(P/d)>=4u/5, log(hn/(dqe)) is comparable to X for
1<=h<=exp(s), and Peq/(hn) is exponentially small since
u<=X/3, s<=X/27, log e=O_A(log X), and kappa is small.
The log-frequency factor is absorbed by decreasing beta.
Choose kappa<beta/4. Here s>=64X^(5/8), so all fixed powers of
X are negligible against exp(beta*s/4).

Apply independent square Selberg upper majorants to b with level
P^(1/10) and to its cofactor with level Z, using the squarefree
weights of PR95 (absolute value <=1, main quadratic form 1/G_T,
G_T=sum_{r<=T,squarefree}1/phi(r)>>log T). In the expanded
congruences d and e are the respective lcms. No coprimality of
d and qe is required: the two conditions are on different
coordinates after b=dv. The main term is
  P/(q G_{P^(1/10)} G_Z).
The error is O(P exp(-beta*s) (1+u)^3 Z^2), using
sum_{r,t<=P^(1/10)}1/lcm(r,t)<< (1+u)^3.
This is o(P/(q*u*log Z)) by q<=exp(kappa*s).
Prime b passes the first majorant; the Z-rough cofactor passes
the second. Divide the count bound by P to obtain (1).
For b0=tau(q), earlier ownership b0<d(p,j)<(j+1)*2P implies
floor(b0/(2P))<=j. There are at most
(J-floor(b0/(2P)))_+ slots. This exact suffix lemma is Lean-checked;
summing (1) over them gives (2). No lower sieve for primes as the
integer variable is used here.

## 3. Anchor retirement at arbitrary n (written)

The reciprocal mass of p|n in this prime block is at most
X/(P*u), since their product divides n. Discard them.
Any Z-rough cofactor c(p,j) sharing a prime q with n has q>Z;
q divides n-d(p,j) and n, hence q divides d(p,j).
For each such q there are at most floor(H/q) positive offsets
through H. At a fixed offset d, there are at most
K0=ceil(X/u) distinct target primes p in the block dividing n-d,
by their product; j is uniquely determined by p and d.
Thus the weighted row incidence of this seed is at most
  (H/q)*K0/P = 2J K0/q.
Both the progression bound without an artificial zero row and
its scaled weighted form are Lean-checked.

Retire seeds Z<q<=B(P) using (1), and seeds q>B(P) using that
elementary row budget. For any z>1,
  sum_{q|n, q prime, q>z}1/q <= X/(z log z),
again by the product of distinct divisors. Total contaminated
rough SLOT mass is therefore at most
  O(J/(u log Z)*X/(Z log Z) + J K0 X/(B(P) log B(P))).
This is o(J/(u log Z)) for every fixed A>=1: the first ratio
is O(1/log X), even at A=1, and the second is exponentially
small. This estimate is pointwise, not an average over n.
In particular an arbitrary anchor cannot consume a positive
fraction of the rough cofactor demand in the high blocks.

## 4. Retire comparable positive blockers and early acquisition (written)

Here is the PR136 argument with no primorial hypothesis.
Let Q be the primes P/R<=q<=H with 0<tau(q)<=H and let
K=ceil(X/log(P/R)). Any owner carries at most K such labels.
Define S_loc as selected positive weight on
  L=P/(RF) <= b <= H, Pminus(n-b)<=F*b.
The localized upper sieve of PR95 gives
  S_loc << X^2 (log X)^2/u^4.                                 (3)

Parameter details: n-b>F*b for b<=H and large n, so marks
counted are composite. Charge to distinct least primes r.
The b>=X^2*r part costs O(log X/X^2), using Mertens and owner
uniqueness. Otherwise L/X^2<r<=F H; this covers O(log X)
dyadic r blocks with log endpoints v=u+O(log X). The PR95
two-coordinate upper sieve (estimate (4)) with Z'=exp(eta*v^3/X^2)
counts primes r in a block (T,2T], with frac(n/r) in an interval
of length t>=1/(2F) and floor(n/r)-j rough to Z', by
O(t*T/(v log Z')). It is valid since v>=X^(7/8),
v<=X/2, log F=O(log X), and log F=o(v^3/X^2).
For j>=1 sum 1/(jT), j<X^2; for j=0 split the range
frac(n/r)>=1/F into dyadic intervals and sum 1/(tT).
Each block costs O(X^2 log X/u^4). This proves (3).
This step uses the WRITTEN analytic estimate in PR95, not
an already Lean-certified bound. In particular no lower bound
is extracted from its upper sieve.

Split q in Q at b=tau(q)<q/F versus b>=q/F. Far owners have
0<b<H/F, at most H/F distinct positive integer offsets;
each carries at most K labels of weight <=R/P. Near owners
lie in S_loc and each label has 1/q<=2JR/b. Thus
  h(Q)=sum_{q in Q}1/q <= 2JRK(1/F+S_loc).
For each q in Q, later conflicting rows d<=H lie on
b+kq, k>=1, at most H/q rows, each carrying at most K target
labels. Their weighted incidence is <=2JK/q.
Every early acquired nonseed p with tau(p)<=H belongs to Q.
Every positive blocker q>=p/R of a target slot belongs to Q
because q divides d-b and is at most H. Therefore the union
of those bad target primes has mass
  B_bad <= (1+2JK)*2JRK(1/F+S_loc).
Multiplying by u and inserting (3), K<<X/u, R<<X^(1/4),
J<<log^2 X gives
  u B_bad << X^(17/4)(log X)^6/u^5
              + X^(-11/4)(log X)^4/u = o(1)
uniformly for u>=4X^(7/8). This discards entire bad primes,
not only a fraction of their slots. The actual owner height
and incidence budgets are valid at arbitrary n: no wheel
assumption enters the argument.

## 5. Rough window supply and conclusion (written)

PR97's quotient moment proof extends to arbitrary n and sieve
cutoff Z=X^A. For every fixed D0,B0, Suzuki Lemma 7 and
Erdos-Turan give residue discrepancy O(P X^(-B0)) for floor(n/p)
modulo d<=X^D0 over the primes in this block. Indeed log(nh/d)
is comparable to X for polynomial frequencies, the prime
exponential sum threshold exp(C_A X^(2/3)(log X)^(1/3))
is below P, and P/(nh/d) is exponentially small. This does
not average over endpoints n.

Use the one- and two-dimensional fundamental lemma at cutoff Z
and polynomial levels Z^s0 with s0 sufficiently large fixed
for any prescribed relative error; the error from all moduli
is negligible by choosing B0 large. Write V=prod_{ell<=Z}(1-1/ell).
For a prime p let C_p count slots c(p,j) rough to Z.
The individual slot probability is (1+o(1))*V. For distinct
slots separated by h<J, the pair probability is zero when h
is odd, and otherwise (1+o(1))*V2(h) with
  V2(h)/V^2=2 C_Z prod_{ell>2,ell|h}(1+1/(ell-2)),
  C_Z=prod_{2<ell<=Z}(1-1/(ell-1)^2).
The normalized ratio averages to 1+o(1) over ordered off-diagonal
pairs: expand the product by odd squarefree divisors d with
g(d)=prod_{ell|d}1/(ell-2); sum g(d)/d=1/C_infinity converges.
For each d the triangular factor
(2/J^2) sum_{k>=1,2dk<J}(J-2dk) tends to 1/(2d) and is bounded
by that value. Dominated convergence proves the average.
The pair sieve has dimension two and a uniform positive lower
bound relative to V^2 for even h. Thus
  E C_p~JV, Var(C_p)=o((JV)^2)+O(JV).
Here expectation is over p in a SINGLE block of a fixed n.
Since JV~e^(-gamma)*log X/A, almost every p has at least
JV/2 rough slots by Chebyshev. Prime reciprocal mass is
comparable to prime count divided by P, by PNT.
The total seed-contaminated slot mass in Section 3 is
o(J/(u log Z)); Markov removes o(1/u) prime mass to ensure
at least JV/4 seed-free rough slots remain. Discard the bad
target mass of Section 4 and p|n. For every remaining p,
tau(p)>H and the Lean theorem cofactor_seed_or_positive
forces an earlier q distinct from p dividing the cofactor.
Every seed is excluded, every positive q>=p/R is excluded,
and roughness implies q>Z. Two slots of this p cannot share
a label q>Z>=J, since it would divide their positive
index difference <J. The Lean theorem distinct_positive_family
certifies this last entire transport. Claim proved on paper,
subject to independent analytic review.

## 6. EXACT MISSING IMPLICATION for full #460

Let W(n) be the strict selected reciprocal sum (including
all positive offsets, not proper-only). Let P range over the
complete dyadic blocks above. Let G(n,P) be all rows (p,j) with
p in the block, p not dividing n, tau(p)>H, cofactor Z-rough,
seed-free, and no positive earlier blocker q>=p/R.
Every such row has a genuine positive legal blocker.
The theorem proves sum_{G(n,P)}1/p >>_A J/(u log Z)
for every block. There are Theta(X) blocks, so define
  D(n)=sum_P (u log Z/J) sum_{(p,j) in G(n,P)}1/p >>_A X.
Use ANY legal assignment sigma of one blocker per row, and let
  C_b^sigma(n)=sum_P (u log Z/J)
       sum_{(p,j) in G(n,P), tau(sigma(p,j))=b} 1/p.
The block is implicit in the prime p (blocks disjoint).
All b are actual positive selected offsets. The sum of C_b is
EXACTLY D(n), even with cross-prime reuse or shared owners.
No averaging, no distinct-owner assumption, no missing charges.

A precise sufficient missing implication is: for every fixed C,
on every unbounded sequence n with W(n)<=C, there exists a legal
assignment sigma (allowed to depend on n) for which
  sum_b (C_b^sigma(n) - X/(sqrt(log X)*b))_+ = o(X).           (OPEN)
Indeed D(n)<= X W(n)/sqrt(log X)+that excess=o(X), contradicting
D(n)>>X. This is a row-incidence tariff, DIFFERENT from the old
prime-reciprocal excess of PR43, which is known to fail.
No estimate of this excess is proved or asserted plausible from
finite data. Formula (2) helps bound small-modulus incidences,
but cannot on its own transfer their sum to actual owner costs.
The difficult middle-modulus range is B(P)<q<p/R and the
remaining global problem is cross-prime and shared-owner reuse
across all blocks at the same n. Proving the displayed implication
would rule out every bounded subsequence and establish full
pointwise strict divergence. A falsifier of that sufficient
implication would not by itself refute #460. Exact primorials
are no longer the only endpoints of the reduction.

## 7. Finite certification and replay

The checked module imports the actual AcquisitionFixedPoint
ledger. It establishes the exact quotient hit identity,
arbitrary-anchor seed/positive classification, distinct
cofactor blocker family, pool cardinality, chronological suffix
cardinality, exact seed hit count, scaled weighted seed capacity,
and residual budget arithmetic. Thirteen #print axioms audits;
only propext, Classical.choice, Quot.sound. The committed source
blob 9d75bc4bc9282acefff5fa243ea87c29263f85be (SHA256
90ccdc08f54e9e5779a335a3ea5aa1cb72fa61c42fc153dfe58e54ea5b60e1ec)
was downloaded by commit b5c4764a75d0084e24fe0a7f28abd67dbb8c9c7f
and compiled in an isolated directory with the exact pinned
AcquisitionFixedPoint.lean source, Lean 4.36.0 warning-as-error,
exit 0. No local full Mathlib Lake build or analytic formalization
is claimed. The independently written Python factor-vs-gcd
regression checks 515 endpoints, 2638 block configurations,
7416 actual blocker incidences, 1942 weighted seed budgets,
41481 family checks, 1167 family slots, 12 multi-slot families,
and strict, seed and shared-row controls. Normal mode exit 0;
the replay script also requires optimized mode and all named
standard-axiom reports. Exact-head CI required before merge.
No external submission.

Reproduce from repository root:
  bash research/check-seed-retirement.sh
