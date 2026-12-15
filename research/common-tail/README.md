# Arbitrarily large falls and rises of the full anchored greedy sum

**Falsified implication.** A change of one in the endpoint does not
give a uniformly bounded change in the full sum, even in one direction.
This holds for the actual strict greedy rule with offset 0 selected.
It does not decide whether the full sum tends to infinity.

## Statement and explicit sequence

Write S(n) for the sum of 1/d over selected 0<d<n and P(n,Y) for
the part with d<=Y. At each d select exactly when n-d is coprime to
every earlier selected mark, including n. Put T(n,Y)=S(n)-P(n,Y).

Let Y run through the odd primes >=5, Q be the product of primes <=Y
and G be the square of the binary digit count of Y. For each integer
A in [Q³,2Q³) congruent to -1 mod Q compute B(A) defined below.
Choose the smallest minimizer and put M=A+1. This finite prescription
is strictly increasing since the next Q is more than twice as large.

**Written theorem.** On these same four consecutive endpoints,

    S(M-1) - S(M)   = sum_{p<=Y} 1/(p-1) - 1 + O(e_Y),
    S(M+1) - S(M)   = 1/2 + O(e_Y),
    S(M+2) - S(M+1) = sum_{2<p<=Y-2} 1/(p+2) - 1/6 + O(e_Y),

where p ranges over primes and e_Y=(1+log log Y)/log Y. In particular
the first and third differences are both log log Y + O(1) and tend
to infinity. Equivalently, both are log log log M + O(1), using the
elementary Chebyshev bounds log Q comparable to Y. Only the estimate
in Y is needed. Neither statement controls the absolute size of S(M).

## 1. Finite comparison (Lean)

For 1<=t<A put m=A-t and p(t) equal to its least prime factor, with
p(t)=infinity for the unit. Define B(A) as the sum of the following
five nonnegative quantities. The last two sums use prime indices.

    (1/Y) #{t<=Y : p(t)>Y}
    sum_{t>Y, p(t)>t+Y} (1/t - 1/(t+Y))
    sum_{t>Y, Y<p(t)<=t+Y, t<G p(t)} 1/t
    (1/Y) #{p<A : p<=Y}
    sum_{Y<p<A} 1/(G p).

For all 0<=s,r<=Y<A with Y,G positive,

    |T(A+s,Y)-T(A+r,Y)| <= B(A).                              (1)

Indeed every offset above Y at A+s is uniquely s+t with 1<=t<A.
In the directed comparison charge a selected mark on the s side
to a prime divisor p<=Y or Gp<=t if possible. Distinct such marks
use distinct primes by actual greedy coprimality, so the last two
terms suffice. Otherwise the mark has no such divisor. The first
term handles t<=Y, including any crossing of the fixed cutoff.
For t>Y and p(t)>t+Y the mark is selected on both sides, since a
common prime with any earlier mark divides a positive gap at most
t+Y. Only the change of denominator remains. Every other unpaid
row lies in the third term. Reverse the roles for the other direction.
The same B(A) works for the whole window, without summing over shifts.

CommonTail.lean proves (1) in cross-added form for every integer
scale K, with floor(K/d) weights. Take K=(G*(A+Y))! to include
every denominator in the comparison, then divide by K. The proof
uses the merged Acquisition.Greedy predicate. Valley.lean also
proves a finite lower bound for both jumps with a common error.
For s=0 or 3 and r=1 or 2, whenever Q divides A+1, it gives

    S(A+r) + sum_{1<=d<=Y, 2<d+1-s<=Y prime} 1/d
       <= S(A+s) + 3/2 + B(A).                               (2)

Here primality applies to d+1-s. This suffices for unbounded jumps
once B is controlled. The exact constants below use a slightly
more precise prefix enumeration on paper.

## 2. Uniform bound over a finite set of lifts (paper)

For **any** fixed residue 0<=a<Q, let A=a+Qk with Q²<=k<2Q².
We prove, with absolute constants independent of the residue,

    mean_k B(A) << (1+log log Y)/log Y.                       (3)

This covers the whole strict tail up to A-1. There is no limiting
passage at fixed modulus and no comparison of unrelated minima.

Here are details of the elementary sieve estimates used below.
Write V(y)=prod_{p<=y}(1-1/p). We use pi(x)<<x/log x and
1/V(x) comparable to log x for x>=2. For completeness the product
of primes in (m,2m] divides binom(2m,m)<=4^m, giving
sum_{p<=x} log p << x by dyadic summation and hence the pi bound
by splitting at sqrt(x). The Euler product dominates the harmonic
sum through x. For the reverse inequality compare to the product at
exponent 1+1/log x, bounded by 1+log x by integral comparison.
The log of the ratio is O(1) since higher powers are summable and
sum_{p<=x} (log p)/p << log x by dyadic summation. This also gives
sum_{p<=x} 1/p = log log x + O(1). For the optional lower bound
on log Q, the central binomial is at least 4^m/(2m+1) and each
prime exponent is at most floor(log(2m)/log p) by the factorial
valuation formula. Powers of exponent >=2 contribute at most
O(sqrt(m) log(2m)) to its logarithm.

For an interval of L consecutive integers, forbid one residue for
each prime y<q<=R, with y>=1. The number surviving is

    << L log(2y)/log R + R^4,   R>=2.                        (4)

To see this, use squarefree d<=R composed of these primes, including
1, and write H=sum_d 1/phi(d). The harmonic sum through R is at
most H/V(y). Indeed group by the radical of the part supported on
primes above y and extend each geometric progression to infinity.
For a fixed radical d the resulting high-prime factor is 1/phi(d).
Thus H >> log R/log(2y), also when R<=y. With hit indicator I_d
for the simultaneous forbidden residues at primes dividing d,
put u_l=mu(l)/(phi(l) H) and lambda_d=d sum_{d|l} mu(l/d) u_l
over the same support. Then lambda_1=1 and |lambda_d|<=d.
The square of sum_d lambda_d I_d majorizes survival. CRT gives
L/lcm(d,e)+O(1) for each pair. Expanding gcd(d,e) as the sum
of phi over common divisors gives the main coefficient
sum_l phi(l)(sum_{l|d} lambda_d/d)^2 = sum_l phi(l) u_l^2 = 1/H
by inversion. The total absolute rounding error is O(R^4).

Consequently any interval of length X>=Y has O(X/log Y) integers
avoiding one residue per prime <=Y. Apply (4) with y=1 and
R=min(Y,floor(X^(1/8))), with bounded X absorbed in the constant.
The first term of B is therefore O(1/log Y) for every A. On each
dyadic block X<t<=2X above Y, the second term is O(Y/(X log Y))
by the same estimate, so its total is O(1/log Y). The last two
terms together are O(1/log Y) by the prime bounds, G comparable
to (log Y)^2 and log A << Y.

It remains to average the third term. Prime marks contribute
O(1/log A) pointwise since A-t<=t+Y implies t>=(A-Y)/2, and
there are at most pi(A) such marks. The unit never contributes.
For a composite mark its least prime p satisfies

    Y<p<=sqrt(2Q³),     t>Y,     p/2<t<Gp,     gcd(a-t,Q)=1.

At fixed p,t, the congruence p|a+Qk-t restricts k to one class
mod p. Write k=k0+pj. There are at most Q²/p+1 consecutive j.
Every prime Y<q<=R=floor(p^(1/16)) must miss the mark. Each
forbids one residue of j since q divides neither Q nor p.
By (4) the proportion among the original Q² values of k is

    << log Y/(p log p) + p^(1/4)/Q² << log Y/(p log p).

For the absorption, p^(5/4) log p << Q^(15/8) log Q = o(Q²).
Small cutoffs are harmless, and p>Y grows. We can drop positivity
and all remaining mark constraints for this upper bound.

For a given p, partition [p/2,Gp) dyadically. On each block of
length X>=p/2, the allowed t avoid one class per prime <=Y.
If X<Y extend to length Y<=2X. Thus their sum of 1/t over all
blocks is O((1+log G)/log Y). Multiplication and summation give

    mean third term << 1/log(Q³) + (1+log G) sum_{p>Y} 1/(p log p)
                    << (1+log log Y)/log Y,

by the dyadic prime count. This proves (3). The chosen minimizer
in the residue -1 has B(A) at most this mean. In fact for each
residue the proportion with B(A)>sqrt(e_Y) is O(sqrt(e_Y)).
Only the minimizing lift is used for the statement.

## 3. Reading off the jumps (paper)

For M=A+1 divisible by Q, the selected positive offsets through Y
are as follows for odd Y>=5.

| Endpoint | Selected offsets |
| --- | --- |
| M-1 | p-1 for primes p<=Y |
| M | 1 |
| M+1 | 1, 2 |
| M+2 | 1, 3 and p+2 for primes 2<p<=Y-2 |

At M-1 a smaller prime dividing M-p would divide p, impossible,
so p-1 is forced. For composite d+1<=Y+1 an earlier prime factor
q<=Y already occurs at q-1. The endpoint d=Y uses that Y+1 is
even. At M and M+1 the selected mark M kills all offsets beyond
the listed ones, and M-1 is coprime to M and M+1 since M is even.
At M+2 the even offsets are excluded and 3 survives because M-1
is coprime to M+2 and M+1 (2 and 3 divide M). For an odd prime
p<=Y-2 any conflicting prime at p+2 divides a gap <=p+2<=Y
and therefore divides M. It must equal p, whose only earlier hit
is the rejected offset 2. A composite d-2 has an earlier prime
factor already represented, either by the anchor or by q+2.

Subtract the prefix sums and apply (1) and (3). The prime reciprocal
estimate above and the summable shift corrections give the claimed
growth. A bounded minimum is not inferred from a large change.
In particular the common tail could itself diverge. This falsifies
uniform bounded adjacent variation as a way to transfer lower bounds
between nearby endpoints. The pointwise Erdős #460 alternative remains open here.

## Scope and reproduction

Base f1f50e81bb4cd59aa74103974ea60395b4770859. Related drafts
[#123](https://github.com/Svyable/erdos-460/pull/123) for the prefix,
[#131](https://github.com/Svyable/erdos-460/pull/131) for forced
expiry, [#120](https://github.com/Svyable/erdos-460/pull/120) for
aligned upper transport. No analytic estimate from those drafts
is assumed. No priority claim.

Run `bash research/common-tail/replay.sh` at the repository root.
The script checks the pinned Lean 4.36.0 compiler and imported source
blob, builds the three modules in a fresh directory, replays the two
new modules with leanchecker, and checks eleven named axiom reports.
It runs independent gcd and factor scans under normal and optimized
Python. The scaled witness at M=510510 has fall >1.149 and rise >0.469.
Each reported numerator divided by 10^15 is a lower bound, and adding
the reported count to the numerator gives an upper bound. This finite
example alone does not prove unboundedness. No full Lake build or
formalization of the analytic estimate is claimed.
