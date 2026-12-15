# Uniform rough factor-rank window: elementary weighted moment bound

Status: WRITTEN analytic theorem using classical Chebyshev/Mertens
bounds, COMPUTATIONAL exact finite controls, Lean arithmetic candidate
only (no local Lean executable). Not a resolution of Erdős 460, no
priority claim, no external submission.

Parent #118 at 4357a250a44cc62783f996d91fd004e3f6909241.
Comparison: #108 power-delay obstruction, #119 first-hit minorant,
#95 upper-band sieve, and main's already audited proper-only mean
(README.md / Solution.lean, Li's analytic input). The original #460
statement and forced rough reduction:
https://www.erdosproblems.com/460
https://arxiv.org/abs/2606.17955
No imported distribution theorem is silently promoted to a pointwise
statement. The new argument does not use Suzuki, short intervals,
or independence of prime factors.

## 1. Specification and two uniform mean estimates

Omega(m) counts prime factors WITH MULTIPLICITY, Omega(1)=0;
Pminus(1)=infinity. The actual strict anchored or unanchored greedy
weight is W(n)=P(n)+R(n), where P is proper and R is forced rough.
Define R_{<=K}, R_{>K} by Omega(n-a)<=K, >K respectively, with
1<=a<n and Pminus(n-a)>a. The unit is included with rank zero.
All rank intervals below are on the SAME endpoint.

**Theorem A (written).** There is an absolute C such that for every
integer N>=3 and integer K>=0,

  sum_{2<=n<=N} R_{<=K}(n) <= C N min(K+1,1+loglog N).

This replaces the uncontrolled O_K(N) fixed-rank constant in #118.

**Theorem B (written).** For each fixed 0<epsilon<=1,

  sum_{2<=n<=N} R_{>(1+epsilon)loglog N}(n)
    <<_epsilon N (log N)^(-3 epsilon^2/16).

In particular the extremely high rank tail cannot be the sole
source of a pointwise divergent lower bound. This is a statement
about endpoint means, NOT a pointwise upper bound or an estimate
along exact primorials.

## 2. Multiplicative log identity (the new mechanism)

For 0<=z<=5/4 and real t>=1 let f_t be completely multiplicative
with f_t(p)=z for p>t, zero otherwise, and f_t(1)=1. For m>1,

  f_t(m) = z^Omega(m) 1_{Pminus(m)>t}.

The logarithmic identity, exact for each N and t, is

  sum_{m<=N} f_t(m) log m
    = sum_{d<=N} f_t(d) sum_{p^j<=N/d} f_t(p^j) log p.        (1)

Indeed log m=sum_{p^j|m} log p, and complete multiplicativity
allows f_t(p^j d)=f_t(p^j)f_t(d), EVEN for p|d. Counting distinct
prime factors instead of multiplicity breaks this step.

Put beta=log(5/4)/log 2 < 1/2. Chebyshev theta(u)<<u implies,
uniformly in 0<=z<=5/4 and U>=2,

  sum_{p^j<=U} f_t(p^j) log p <= sum_j (5/4)^j theta(U^(1/j))
    << U.

For j=1 this is Chebyshev; each j>=2 contributes
O(U^(beta+1/2)), and there are O(log U) such j. Their total is
O(U) since beta+1/2<1. The sum is zero for U<2.

For m>sqrt(N), log m>=log(N)/2. For m<=sqrt(N), use
f_t(m)<=m^beta. Inserting these in (1) gives

  sum_{m<=N} f_t(m)
    << N^((1+beta)/2) + N/log N * sum_{d<=N} f_t(d)/d.        (2)

The Euler product bounds the last sum by
prod_{t<p<=N}(1-z/p)^(-1). Because z<=5/4<2, the log of this
product is z sum_{t<p<=N} 1/p+O(1) with absolute uniform error
(the sum of quadratic and higher prime powers converges).
By Mertens, for 1<=t<=N,

  sum_{m<=N} f_t(m)
    << N^((1+beta)/2)
       + N/log N * (log N/log max(2,t))^z.                  (3)

All constants here are uniform in z,t,N. This is an elementary
multiplicative mean bound, not a short-interval sieve.

## 3. Tilted rough mean and rank cuts

Define
  G_z(N)=sum_{2<=n<=N} sum_{a rough at n} z^Omega(n-a)/a.

Transpose exactly as in #118, now retaining the rank tilt:
  G_z(N)=H_{N-1}
    + sum_{2<=m<N} z^Omega(m) H_{min(N-m,Pminus(m)-1)}.

Here 0^0=1 at the unit. Since H_{p-1}<<log p for p>=2, use
  log Pminus(m)=integral_{1}^{N} 1_{Pminus(m)>t} dt/t
for 2<=m<=N. The bound (3) controls the transposed integral.
The first error integrates to O(N^((1+beta)/2) log N)=O(N).
The segment 1<=t<=2 costs O(N (log N)^(z-1)+N).
On 2<=t<=N set v=log t/log N. We obtain

  G_z(N) << N [1+(log N)^(z-1)
                       + integral_{log 2/log N}^1 v^(-z) dv].

For 0<=z<1, this is
  G_z(N) << N min((1-z)^(-1), 1+loglog N),
with absolute uniform constant (absorbing the additive terms).
For z=1 it is O(N(1+loglog N)).
For fixed 1<z<=5/4 it is O_z(N (log N)^(z-1)).

Proof of A: K=0 consists only of unit marks. For K>=1 set
z=K/(K+1). For every rank r<=K, z^r>=z^K and
z^(-K)=(1+1/K)^K<=e. Multiply the tilted mean bound by z^(-K).
For the min with 1+loglog N the same estimate applies (or use
the total rough mean bound at z=1).

Proof of B: put z=1+epsilon/4 and r0=(1+epsilon)loglog N.
Every rank r>r0 has z^r>=z^r0. The high-rank total is bounded by
z^(-r0) G_z(N). Its logarithmic exponent is
  (z-1)-(1+epsilon)log z
   <= epsilon/4-(1+epsilon)(epsilon/4-epsilon^2/32)
   <= -3 epsilon^2/16
using log(1+h)>=h-h^2/2 and epsilon<=1. This proves B.
No exchange of endpoint averages with a pointwise limit occurs.

## 4. Exact pointwise hard-set gate (rate-sensitive)

Let g_N be a positive desired lower bound tending to infinity;
use the dyadic endpoint block N<n<=2N. Let C>=1 bound the sum
of the proper mean constant on main and the constant of A, so
  sum_{n<=X}(P(n)+R_{<=K}(n)) <= C X (K+1).
For any fixed epsilon in (0,1] define
  U_N=ceil((1+epsilon)loglog(2N)),
  K_N=min(floor(g_N/(32C)),floor(U_N/2)).
Define the easy and middle rank masses at each individual n:
  e_N(n)=P(n)+R_{<=K_N}(n)+R_{>U_N}(n),
  b_N(n)=R_{K_N<Omega<=U_N}(n).
Then W(n)=e_N(n)+b_N(n) exactly. All quantities nonnegative.

By A plus the proper mean, at most N/4 endpoints have
P+R_{<=K_N}>8C(K_N+1). By B, at most o(N) have R_{>U_N}>1.
Consequently for all large N, at least N/2 endpoints satisfy
e_N(n)<g_N/2: 8C(K_N+1)+1<=g_N/4+8C+1<g_N/2
eventually. Define H_N to be the set of ALL endpoints n in this block
with e_N(n) < g_N/2. Thus |H_N| >= N/2.

If W(n)>=g_N on the entire block then b_N(n)>g_N/2 for EVERY
n in H_N. Conversely if b_N(n)>=g_N/2 on EVERY n in H_N, then
W(n)>=g_N/2 on the ENTIRE block: outside H_N the easy mass
already pays it. This converse is pointwise and requires the
universal quantifier on H_N; its mean or density cannot replace
that quantifier. If full divergence holds, some g_N->infinity
exists (take the block minimum); then K_N->infinity.
The growth criterion is therefore equivalent up to factor two
to the existence of g_N->infinity with this uniform hard-set
middle-rank lower bound. The hard set is nonempty, not a
vacuous conditional.

For every term of b_N the height bound of #118 gives
  (a+1)^(K_N+1) <= n-a < n,
so a<(2N)^(1/(K_N+1)). In particular for a proposed rate
g_N=c loglog N, the hard set requires a positive-order mass
from ranks comparable to loglog N at offsets at most
exp(O_c(log N/loglog N)). For mere divergence, K_N grows at
whatever slower rate the proof earns. This excludes trying
to prove a divergent lower bound via just bounded rank,
or via just ranks above U_N. It does not exclude a different
pointwise argument not using ranks.

**NEXT_FLIP (open):** on every actual hard endpoint, force
a lower bound for the middle-rank rough harmonic mass at
these subpower offsets, or construct a single unbounded
sequence on which all the rank and proper contributions are
bounded. Do not use the positive proportion of hard endpoints
as a substitute for the all-endpoint estimate. The exact
primorial problem is also unresolved; these endpoint means
give no control on that sparse sequence. Averages are used
only to prove a limitation of rank-based strategies and to
show that the new hard set cannot be ignored.

## 5. Tests / certification boundary

python3 research/check_rank_window.py
python3 -O research/check_rank_window.py
lean -DwarningAsError=true research/RoughRankWindowCore.lean

Both Python modes ran locally: 4032 exact coefficient-of-log-p
identities, 24 exact weighted transpositions, 96 rank-window
checks, direct gcd greedy membership, square multiplicity,
unit and strict-boundary controls. All arithmetic fractions
exact, no float comparison. The core-only Lean candidate
proves cross-multiplied tilt monotonicity and the same-endpoint
payment implication; it does not prove the prime-power
log identity, analytic mean or hard-set quantifier.
Lean is unavailable locally; exact-head CI required.
No PURE label, no independent analytic referee audit,
no full resolution or registry action.
