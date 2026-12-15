# Binary CRT wheels: two active owners with bounded prefixes

**Status:** finite exact anchored theorem (Lean core); sparse-batch
construction (written, using Dirichlet reciprocal divergence in reduced
prime progressions); computation (finite checks only). Not a solution of
#460, no priority or registration claim.

Base main: f1f50e81bb4cd59aa74103974ea60395b4770859.
Toolchain: leanprover/lean4:v4.36.0. The only imported research module
is the merged AcquisitionFixedPoint.lean, with its strict anchored
Greedy predicate. No dependence on unmerged hypotheses. The first
clean-room quotient obstruction already occurs in PR #81, so it is
not duplicated here. Compare #125 and #129 (single shifted wheel):
the construction below allows BOTH initial owners to accumulate
unbounded reciprocal-prime mass and arbitrarily small excess cost.

## 1. Exact finite theorem and sharp boundary

Write G_n for the greedy offset set, including 0, and put
W(n,D) = "every prime p <= D divides n or n-1".
For D >= 2, n > a >= 2, and a <= 2D+3:

    a in G_n iff gcd(a,n)=gcd(a-1,n-1)=1.                 (1)

Indeed 0 and 1 are always selected. A candidate surviving them has
odd mark n-a. If two surviving marks collide through a prime p,
then p>D (the wheel claims every smaller prime), p is odd, and
p divides their even offset gap. Thus the gap is >=2p>=2D+2.
A competing owner b>=2 cannot cause a rejection at a<=2D+3.
The gcd complement identities turn survival into (1).

For 2<=a<=D, if E is the primes assigned residue 1 and F the primes
assigned residue 0, equation (1) is exactly:

    all prime factors of a lie in E;
    all prime factors of a-1 lie in F.                    (2)

Here 1 has empty prime support. This is a complementary smooth-pair
condition, not an independence approximation.

Sharpness: n=11,D=2,a=8. The genuine history is
[0,1,2,4,10]. Offset 8 survives 0 and 1 but its mark 3
collides with mark 9 at selected offset 2. At n=12,D=2,a=7,
the boundary 2D+3 itself is selected. An unordered maximal
pairwise-coprime fake history at n=11 is [0,1,4,8,10]:
all excluded marks have some selected common prime, but offset
2 is blocked only by a LATER owner. It violates (1).
The exact cutoff is not claimed necessary: n=14,D=3 gives
agreement through 9 although 3 divides neither 14 nor 13.

## 2. Written theorem: two large owner masses, arbitrarily small prefix

For every real epsilon>0 there are complementary sets E,F of primes
with

    sum_{p in E} 1/p = sum_{p in F} 1/p = infinity,

such that the positive integers a satisfying (2), together with 1,
have total reciprocal mass at most 1+epsilon.

In particular there is an explicit increasing sequence of actual
integer endpoints n_k and cutoffs D_k tending to infinity with

    sum_{1<=a<=D_k, a in G_{n_k}} 1/a <= 1+epsilon;
    sum_{p<=D_k, p|n_k} 1/p -> infinity;
    sum_{p<=D_k, p|n_k-1} 1/p -> infinity.

"Explicit" means a terminating arithmetic recursion for each finite
stage using prime enumeration, CRT, rational comparisons and finite
Euler products, with rational epsilon>0 sufficient for all real
epsilon>0. It does not claim efficient computation.

### Construction

Build a finite E_{k} in stages, starting with E_0 empty. All newly
chosen E primes exceed the preceding cutoff. At the start of each
stage extend the cutoff until the newly traversed primes have
reciprocal mass at least 1, and permanently declare those primes
F. This is possible by divergence of the prime harmonic series.
All other traversed primes not explicitly chosen for E are also F.

For a finite set A of primes let H(A)=prod_{p in A}(1-1/p)^(-1).
By geometric series H(A) is the sum of 1/m over all A-smooth positive
integers. Fix rational c>0 with c<=1/8 and 8c^2<epsilon/2.
Write t_k=c/k, H_old=H(E_{k-1}). Choose an integer M_k with

    sum_{m>M_k, m E_{k-1}-smooth} 1/m < epsilon*2^(-k)/(4 t_k).

Such M_k is found by enumerating m<=M_k and subtracting their
rational partial sum from the exact finite Euler product.

For each old-smooth m<=M_k (including m=1), reserve a distinct
prime q_m exceeding M_k and the current cutoff. Put these primes
in Q_k and choose them so large that eta_k=sum_{q in Q_k}1/q satisfies

    eta_k <= min(2^(-k-4), epsilon*2^(-k)/(32 H_old)).

Choose the q_m by prime enumeration, allocating the right-hand
bound equally among the finitely many m. Each q_m is coprime to m.

By CRT choose the reduced residue class R modulo prod_{q in Q_k} q
satisfying

    R = m^(-1) mod q_m   for every old-smooth m<=M_k.

Use the classical theorem that the reciprocal sum of primes in any
reduced arithmetic progression diverges (Dirichlet's theorem in its
harmonic form). Take the first sufficiently large primes in this
class (above all q_m and with 1/p<=t_k/2) until their finite sum
delta_k satisfies t_k/2<=delta_k<=t_k. Call this set P_k.
This is a terminating search, not an assumption of equidistribution
for variable moduli. The theorem is applied separately to each
fixed finite stage, with no uniform prime-gap estimate.

Set E_k=E_{k-1} union Q_k union P_k; D_k=max P_k. Permanently
assign every unchosen prime through D_k to F. Later stages only
use larger primes. Let E=union_k E_k, F its complement.
The disjoint P_k have sum >=(c/2)*sum_k 1/k=infinity.
The disjoint reserved F gaps each have reciprocal mass >=1.

### Uniform weighted budget

Every a>1 satisfying (2) has a largest stage k among its prime
factors in E. Partition by three disjoint cases:

(i) At least one factor from Q_k. For a finite prime set with
reciprocal sum s<1, its smooth harmonic product is <=1/(1-s):
expand by total degree r, whose mass is <=s^r by the ordered
r-fold expansion. Hence the mass in (i) is at most

    H_old/(1-delta_k) * eta_k/(1-eta_k)
    <= 2 H_old eta_k <= epsilon*2^(-k)/16.

(ii) No Q_k factor, at least two P_k factors counted with
multiplicity. The same expansion bounds this mass by

    H_old * delta_k^2/(1-delta_k).

(iii) Exactly one P_k prime p and no Q_k factors, so a=m*p with
m old-smooth. If m<=M_k, q_m divides a-1, and q_m lies in E:
this contradicts (2). Thus m>M_k, and the mass is at most

    delta_k * sum_{m>M_k, m old-smooth}1/m
    <= epsilon*2^(-k)/4.

There is no missing multiplicity case: prime powers contribute
according to their exponents in (ii), and a=1 is separate.

For the remaining term note that -log(1-s)<=2s for 0<=s<=1/8.
Because sum eta_i<=1/16, for every k>=1,

    H_old <= exp(2 sum_{i<k}(delta_i+eta_i))
          <= exp(1/8+2c(1+log k)) <= 2 k^(1/4).

Thus the total mass in (ii) over k is at most

    (16/7)c^2 * sum_{k>=1} k^(-7/4)
    <= (16/3)c^2 < epsilon/2.

Together (i), (ii), (iii) have mass <epsilon, proving the claim.
This is a deterministic construction and bound, with no random
mask, density statement, or interchange of endpoint quantifiers.

### Actual endpoints and exact height

Let B_k=prod_{p<=D_k}p. Let r_k be the unique residue in [0,B_k)
that is 1 mod p for p in E and 0 mod p for p in F, for p<=D_k.
Set n_k=B_k+r_k. Then n_k>D_k and n_k is strictly increasing:
B_{k+1}>=2B_k and n_k<2B_k. At each fixed n_k all residues
through D_k are exactly the assigned ones. Equation (2) applies
to every a<=D_k, not merely to an abstract profinite history.
Both owner-mass claims follow from the disjoint stage sums.

Height is explicit:

    B_k <= n_k < 2B_k,    B_k divides n_k*(n_k-1),
    log n_k = sum_{p<=D_k}log p + O(1).

For ANY endpoint realizing a binary wheel through D, the divisibility
B(D)|n(n-1) yields B(D)<=n(n-1). These are exact height constraints.
Our lifted sequence has cutoff only on the primorial logarithmic
scale. We have NOT bounded the contribution from D_k<a<n_k.
In particular, no extrapolation from the finite prefix to the full
sum, to the PR #95 upper band, or to a bounded subsequence is valid.

## 3. Hypothesis ledger and next flip

Lean crosses: strict anchored Greedy, two-owner eligibility,
prime wheel coverage, even collision gap, sharp exact formula,
complementary smooth characterization, boundary controls.

Written crosses: the above finite theorem, elementary geometric
series / Euler products, prime harmonic divergence, CRT, Dirichlet
reciprocal divergence in each reduced progression. The sparse-batch
recursion, infinite sums, and CRT lift are NOT Lean certified.

Falsified: "divergent reciprocal mass at both initial owners forces
divergent prefix cost on every realizing endpoint." Also falsified:
arbitrary unordered maximal prime assignments satisfy greedy order.
This does not falsify any all-input full-sum conjecture.

Exact wall for this construction: control or lower-bound the actual
tail sum over D_k<a<n_k at the SAME explicitly constructed n_k.
A sufficient negative flip is a uniform constant upper bound for
that tail along the constructed sequence. A sufficient positive
obstruction would force the tail to diverge for every such binary
wheel realization. Neither is proved. Neither a primorial prefix
nor this two-owner prefix settles #460.

## 4. Replay

From the repository root, run:

    bash research/binary-wheel/check.sh

The check compiles the exact parent and BinaryWheel with warnings
fatal, audits all 12 named declarations for standard axioms only,
and runs independent gcd and CRT tests in normal/optimized Python.
No full Lake build or independent human mathematical review is
claimed; exact-head CI is separate from local execution.
