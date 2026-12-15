# Which rational residue patterns can keep a greedy prefix cheap?

Let zero be selected. Scan 0<d<n in order, selecting d exactly when
n-d is coprime to all previously selected marks. Write W(n,H) for the
weight of selected offsets 1 through H, and S(n)=W(n,n-1).

Fix a reduced rational r=(v-u)/b, with b positive and u,v nonnegative.
Write E(n,H) for the primes q<=H that do **not** divide bn+u-v and set
F(n,H)=sum over E(n,H) of 1/q. This makes sense for every n. The
natural subtraction in Lean agrees for n sufficiently large.

## Theorem on paper

For every B,C there exists D such that, simultaneously for all n>H>=D,

    F(n,H) <= B and W(n,H) <= C  imply
    r is a nonnegative integer selected at n (possibly the anchor).

The exceptional primes can vary arbitrarily with n. There is no fixed
finite set, density or common sequence assumption. At a nonintegral r
the divergent weight can even be taken from offsets whose marks have
no prime factor <=d. The proof of that strengthening is below.

Conversely, if r=s is a selected nonnegative integer, then

    W(n,H) <= harmonic(s) + exp(2 F(n,H)).

Indeed for selected d>s each prime q dividing d-s cannot divide n-s,
by pairwise coprimality. Reducedness gives b=1. Sum over all numbers
supported on E(n,H), using 1/d<=1/(d-s). Their reciprocal Euler product
is at most exp(2 F) by -log(1-1/q)<=2/q. The empty product includes 1.

Thus for any H_j tending to infinity, H_j<n_j and bounded F(n_j,H_j),
bounded prefix weight is equivalent to eventual selection of the centre.
In particular, along **any** proposed bounded full sequence, F must
tend to infinity for each fixed negative or nonintegral rational. For
a nonnegative integer this is necessary on the subsequence where the
integer is rejected. Taking H=n-1 alone is weak since the exceptional
mass then grows for elementary height reasons. The meaningful control
is for arbitrarily slowly growing H.

This extends the fixed-exception negative integer argument of
[PR 196](https://github.com/Svyable/erdos-460/pull/196) and the signed
wheel analysis in [PR 123](https://github.com/Svyable/erdos-460/pull/123).
It is independent of the adjacent jumps in [PR 151](https://github.com/Svyable/erdos-460/pull/151).
No historical priority or resolution of Erdős 460 is claimed.

## Finite bridge checked in Lean

Affine.lean, Direct.lean and Bill.lean work with the actual
Acquisition.Greedy predicate. A source prime p>max(2,u,v) proposes d<=D
with bd+u=v+kp, where k=1 or k=2. Doubling is allowed only if 2 is
exceptional. A hit means an exceptional prime q<=d divides n-d.

Suppose no selected offset solves be+u=v. If d is rejected, an earlier
selected e shares a prime q dividing d-e. Unless q is a hit, it divides
both bn+u-v and b(n-d), hence kp. It must be p since 2 is exceptional
in the doubled case. Consequently b(d-e) is a positive multiple of p.
It is less than 3p and equality to kp would put e at the centre. The
only remaining possibility is k=2 and be+u=v+p. If d was selected,
use e=d. In both cases 0<e<=d<=3p and be+u-v is p or 2p. Odd prime
factorization here is unique even when the multiplier varies.

For distinct p with one proposed d(p) each and any inventory Q of all
hitting exceptions, affine_bill proves

    sum_p 1/(3p) <= W(n,D) + sum_{q in Q} sum_{p hit by q} 1/(3p).

The exact Lean statement uses floor(K/a) for every reciprocal. Taking
a common multiple of finitely many denominators recovers the displayed
inequality. No condition on how often a single exception can hit is
assumed. clean_bill eliminates the last sum for a hit-free inventory.

The stronger clean_select proves d itself is selected if p>u+1 and
there are no hits. The possible earlier owner must have b=1, d-e=p,
and e=v+p-u>1. Its mark is even, impossible since 0 or 1 already
owns 2. At p=u+1 there is an actual failure. With n=7, b=1, u=2,
v=0, p=3, k=2 and d=4, the mark 3 has no exceptional hit but e=1
owns 3 at mark 6. The weaker payment theorem still holds.
At a selected centre n=6, b=1, u=v=0, D=3, p=d=3, there is no
exception at all, yet the anchor blocks d.

## Arithmetic input Supply (paper only)

Escape.lean separates the analytic statement from the greedy scan.
We prove Supply for every fixed reduced line and natural B,C with
one integer R>0 independent of the starting cutoff Z. The new
exceptional mass allowed in a step is 1/R in scaled weights. Allow
D to depend on Z, and take the scale K>=D. Thus a scaled bound B*K
implies true F(n,D)<=B+1, and a scaled bound K/R on (Z,D] implies
true mass <=1/R + D/K. We will require K>=D*R as well.

Choose z=max(Z,b,3). For a large integer X let D=3X. The following
rules work for every n>D. Choose k=2 if b is odd and 2 is exceptional,
otherwise k=1. Then k is invertible modulo b². Take primes
max(z,u+1,v,3)<p<=X satisfying

    kp = b(n+1)+u-v  (mod b²).

This is one reduced class since gcd(b,u-v)=1. For b=1 it imposes
no constraint. It gives an integer d=(v+kp-u)/b in [1,D] with
d=n+1 mod b. No prime dividing b hits it. A parity exception outside
b cannot hit since kp is then even and bn+u-v odd. For every odd
exception q<=z not dividing b remove the single class

    kp = bn+u-v  (mod q).

That class is nonzero mod q. All hits remaining are therefore above z.

For fixed z these finitely many choices of congruences have harmonic
prime mass at least

    c log log X - O_{z,b,u,v}(1),  c=exp(-3(B+1))/phi(b²)>0.

Indeed the proportion among reduced classes is
(1/phi(b²)) times the product of (1-1/(q-1)) over those odd
exceptions. Each log factor is at least -3/q. Use the Chinese
remainder theorem and the fixed-modulus Mertens theorem for primes
in arithmetic progressions, taking logs and absorbing the convergent
higher prime powers. See K. S. Williams, [Mertens' theorem for arithmetic
progressions](https://doi.org/10.1016/0022-314X(74)90032-8), Theorem 1.
The implicit constant is uniform in n because for fixed z there are
only finitely many choices. No growing-modulus asymptotic is needed.

For any remaining exception q>z a hit requires both p>=q/3 and a single
nonzero residue of p mod q. Uniformly, the sum of 1/p for primes in
that class in [q/3,X] is at most A(1+log log X)/q for an absolute A.
Below q there is at most one term. In [2^j q,2^(j+1) q) the class
has O(2^j/(j+1)) primes, by the following elementary upper sieve.

Write p=a+qm. On the interval of length L=2^j in m, forbid the one
residue for each prime <=T=floor(L^(1/8)) except q. Primes in this
block exceed T. Use squarefree d<=T coprime to q and
J=sum_d 1/phi(d). Grouping the harmonic series through T by the
radical after removing q gives log T <= (1-1/q)^(-1) J.
With mu the Möbius function set y_l=mu(l)/(phi(l)J) and
lambda_d=d sum_{d|l} mu(l/d)y_l on this support. Then lambda_1=1
and |lambda_d|<=d. The square of the sum of lambda_d for d dividing
a+qm majorizes survival. CRT gives L/lcm(d,e)+O(1) for pair counts.
Expanding gcd(d,e) by the totient divisor identity and inverting gives
main coefficient sum_l phi(l)y_l²=1/J. Rounding costs O(T^4).
This gives the claimed block bound, with small j handled directly.
Divide by 2^j q and sum in j to get the stated harmonic bound.

Take R large enough that 2A/R<c/2. The mass lost to all remaining
hits is at most (2A/R)(1+log log X). Choose X so large that the
unhit lower bound after subtracting the **sum** of hit costs exceeds
3(C+2). This X works for every n>D. Dividing by three gives the
desired prime prices. Flooring the left sum loses at most X/K<=1
in normalized units, and flooring the losses only helps. Thus the
unfiltered inventory, with the actual exceptions above z as Q,
satisfies Supply for every K>=D*R. For a noninteger centre b>=2
these same unhit rows satisfy d<p since k<b and v<p. The lemma
clean_rough proves ordinary forced roughness, even without a history.
Applying the same iteration on paper to their weights gives the
rough-only strengthening.

## What crosses the bridge

* **Lean, unconditional.** The blocker split, positive distinct owners,
  fixed-scale weighted bill, direct selection with its boundary and
  factor restriction at a selected centre.
* **Lean, conditional on Supply.** iterate_defect repeats the estimate
  on disjoint intervals at the very same n and K. A cheap prefix with
  total defect <=B*K and no selected centre must spend more than K/R
  of new scaled defect on each interval. After R*B+1 steps this is
  impossible. uniform_escape and moving_cutoff transfer this to every
  longer strict prefix. To pass to rational reciprocals, take K beyond
  the returned K₀ and divisible by all integers through H.
* **Paper.** The analytic input above, the rational conversion, the
  smooth-number upper bound and the rough-only iteration. No result
  here bounds the full tail at a selected centre.

The exact residual for the original problem can also be stated as a
restriction on limiting residues. From any bounded full sequence,
diagonalize so each n mod q eventually stabilizes to a_q. Each fixed
prefix then stabilizes since common primes divide offset gaps.
Every fixed rational r with finite sum of 1/q over primes where a_q
differs from r (ignoring denominator primes) must be a selected
nonnegative integer, by the theorem applied to arbitrary fixed H.
There is at most one such rational since different rationals agree
only at finitely many primes. It remains to exclude bounded actual
sequences with this one selected centre or with no such rational.
The diagonal limit alone cannot bound the tails of the approximants.

## Replay

Base 845af1dce4134112504e8f0458cb1a33a0131ea5, merged acquisition blob
8f72fe48981c6466fd41659726ad9fea33f56ea1. Run
`bash research/affine-defect/replay.sh` in the repository. It builds
from a clean temporary directory, checks named transitive axioms and
replays the new modules individually. The two Python modes compare
literal gcd scans and independent prime-event scans. No full Lake
build, external submission or novelty certification is claimed.
