# Rough factor rank: fixed-degree contributions cannot close #460

Status: finite exact transposition, ledger partition and height theorem
kernel-checked; analytic mean bounds below are written mathematics with
standard PNT/Mertens/Chebyshev inputs. Not a solution or priority claim.
Base: 4adf6820ddf3083584cd6299e9d1063e7a0556b9, Lean 4.36.0.
Read-only comparison: PR #101 rough L1 reduction at 483844b,
#95 upper band at 96c08d8, #97 anchor-candidate transition at 5cdca73.
The small-excess and localized high-band sublogarithmic cap targets
are already obstructed in main research/DelayObstruction.md. No
unmerged result is imported or silently upgraded.

## 1. New arithmetic target: factor rank, not witness-prime mass

Let Omega(m) count prime factors with multiplicity, Omega(1)=0,
and let Pminus(m) be its least prime divisor, Pminus(1)=infinity.
For the actual anchored strict greedy scan, write R(n) for its forced
rough weight, P(n) for proper weight, W(n)=R(n)+P(n). All offsets are
positive and strictly below n. Define

    R_{<=K}(n) = sum_{1<=d<n, Pminus(n-d)>d, Omega(n-d)<=K} 1/d.

The exact all-input decomposition is

    W(n) = P(n) + R_{<=K}(n) + R_{>K}(n).

No prime factors of a mark are charged separately in this formula.

**Written theorem.** For every fixed nonnegative integer K,

    sum_{2<=n<=X} R_{<=K}(n) = O_K(X).

More precisely, the contribution of prime marks has mean 1+o(1);
the contribution of semiprime marks (including squares) has mean
log 2+o(1). Hence the mean of R_{<=2} is 1+log 2+o(1).
The unit mark contributes only O(log X) to the prefix total.
No uniform-in-K constant is asserted.

This is a restriction on proof strategy, not evidence for a bounded
full greedy sequence. Together with the existing certified proper
mean bound on main (Solution.lean and README.md), it implies:

For each fixed K there is C_K such that the set of endpoints with

    P(n) + R_{<=K}(n) <= C_K

has lower natural density at least 1/2 (enlarge C_K to twice a uniform
prefix-mean bound). In particular the sum of the proper part and any
fixed bounded-degree collection of rough marks cannot diverge
pointwise. If full #460 is true, then along these endpoints its
divergence must come entirely from R_{>K}.

Moreover for every high-rank rough mark,

    (d+1)^(K+1) <= n-d < n.

Thus for every fixed delta>0, taking K+1>=1/delta shows that on a
positive-density set of endpoints the remaining potential divergent
contribution consists of rough marks with >K factors and offsets
d<n^delta. This excludes a proof using only finitely many prime-factor
boxes or fixed-power tails, even if the proper contribution is added.
It does not exclude an argument using an unbounded collection of
factor ranks, with uniform control.

## 2. Exact transposition and analytic fixed-rank proof

Use H_0=0, H_j=sum_{d=1}^j 1/d. Reindex by m=n-d, retaining strict
cutoff, the unit and multiplicity:

    sum_{2<=n<=X} R_{<=K}(n)
      = H_{X-1}
        + sum_{2<=m<X, Omega(m)<=K}
            H_{min(X-m,Pminus(m)-1)}.                 (A)

The finite identity is kernel-checked for every natural weight w(d)
in rank_mean_transpose, rank_mark_exact and rank_unit_exact.
For each finite X, choose a common positive integer denominator for
1,1/2,...,1/(X-1), apply the theorem with integral scaled weights,
and divide by that denominator. This rational scaling step is written;
the Lean file uses natural weights. The upper bound rank_mean_budget
is exactly the corresponding least-prime moment.

It suffices to bound, for each fixed k>=1,

    sum_{m<=X, Omega(m)=k} log Pminus(m) <<_k X.         (B)

The O(1) in H_{p-1}=log p+O(1) is harmless even without a counting
estimate, because there are at most X marks. For k=1, (B) is
Chebyshev's theta bound.

For k>=2, uniquely sort the factors p_1<=...<=p_k, let
Q=p_1...p_{k-1}. Since each of the first factors is <=p_k and
Q p_k<=X, we have Q<=X^((k-1)/k). Fix the first k-1 factors.
The number of possible largest factors is at most pi(X/Q).
The classical upper bound pi(t)<<t/log t then gives

    pi(X/Q) << k X / (Q log X).

Writing L=log X, (B) is bounded above by

    C k X/L * sum_{p_1,...,p_{k-1}<=X}
                   min_i(log p_i)/(p_1 ... p_{k-1}).

Here the sum is deliberately over ALL ordered tuples, dropping
the original ordering and product restriction; repeated primes
are allowed. This only enlarges a nonnegative sum.

Group the minimum into log-prime bins
L/2^(j+1) < min_i(log p_i) <= L/2^j for j>=0.
For a tuple in bin j, each p_i exceeds exp(L/2^(j+1)).
The reciprocal-prime sum over this tail is O(j+1), uniformly
in j and X, by the standard prime reciprocal estimate
(or Chebyshev and partial summation). When the lower endpoint
is below 2, the same estimate holds since j+1>>log L.
Thus the tuple sum is at most

    L * sum_{j>=0} 2^(-j) [C'(j+1)]^(k-1) = O_k(L).

The last series converges for each fixed k. This proves (B)
and (A)'s O_K(X) bound. No prime distribution in short intervals,
Suzuki estimate, or assumption about greedy correlations is used.

## 3. Exact first two rank means (written)

Prime marks: their contribution to (A) is

    sum_{p<X} H_{min(X-p,p-1)}.

Discard p<X/(log X)^2 and p>X-X/(log X)^2, at most
O(X/(log X)^2) integer marks, each weighing O(log X).
For the remaining primes the harmonic factor is
log X+O(log log X). By PNT, the resulting total is X+o(X).

Semiprime marks: write m=pq with p<=q primes. Since p<=sqrt(X),
the truncation by X-m can affect only m>X-sqrt(X); there are
O(sqrt(X)) such integers, each costing O(log X).
Consequently the rank-two total equals

    sum_{p<=sqrt(X)} H_{p-1} [pi(X/p)-pi(p)+1]
       + O(sqrt(X) log X).

The subtraction/correction terms cost O(X/log X), by Chebyshev.
Replacing H_{p-1} by log p costs
O(X log log X/log X), since X/p>=sqrt(X) and
pi(X/p)<<X/(p log X). PNT applies with relative o(1) uniformly
for X/p>=sqrt(X). The main term becomes

    (1+o(1)) X * sum_{p<=sqrt(X)} log p/[p log(X/p)].

By partial summation and Mertens' first theorem
sum_{p<=u}(log p)/p=log u+O(1), the prime sum is

    integral_2^sqrt(X) dt/[t log(X/t)] + O(1/log X)
      = log 2 + o(1).

This proves the stated rank-two mean. These analytic statements
are not formalized in the new core. Classical inputs are the
same PNT/Chebyshev/Mertens estimates used throughout the repo;
see also Li's paper https://arxiv.org/abs/2606.17955 for the
existing rough/proper mean framework. No theorem is imported
from a prime-rank asymptotic in that paper.

## 4. Certification and the next exact obligation

RoughFactorRank.lean imports the actual main AcquisitionFixedPoint
ledger. LowRank is existence of a list of primes with product m
and length <=K; unique factorization identifies it with Omega<=K
in the written argument. The core proves existence of a factor
list, the height bound from failure of LowRank, exact finite
transposition, forced membership, and the complete weighted
partition. It does not assume unique factorization to prove height.

Twelve declaration-level audits, all standard axioms only. Exact
replay uses independent trial factorization and actual gcd scan.
No full Lake build or independent referee review. The proof
of the fixed-rank bound and exact rank-one/two constants is
written; PNT/Mertens/real-weight integration remain outside
the kernel certificate. No merge or external submission.

The surviving positive route must force rough mass from an
unbounded range of factor ranks, or else prove an essential joint
lower bound on proper plus rough. A sufficient all-input gate
is a uniform lower bound for high-rank rough mass across growing
subpower offset scales. The fixed-rank theorem does not supply
that gate, and a bounded subsequence of low-rank/proper cost
does not refute full divergence.

Replay from repo root (Lean 4.36.0):

    bash research/check-rough-factor-rank.sh
