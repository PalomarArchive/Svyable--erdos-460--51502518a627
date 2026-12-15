# Exact parity reserve for strict Erdős #460

**Lean:** exact greedy-rule reduction and rational loss bound, no admissions.
**Computational:** independent finite prefix controls, not an asymptotic result.
**Written:** logarithmic loss bound, and an equivalent upper residual when composed
with the written estimate in [#95](https://github.com/Svyable/erdos-460/pull/95).
Neither the all-n divergence nor a bounded subsequence is claimed.

## Specification and proof

Write G_b(n) for the selected offsets 0 < a < n. The test includes the
offset 0 exactly when b is true, but 0 never contributes reciprocal weight.
This is the direct offset condition of
[#64](https://github.com/Svyable/erdos-460/pull/64), with membership outside the
strict domain false. Let C(n,a), for 4 ≤ a < n, mean that every prime
dividing n-a is strictly greater than a/2. The mark 1 qualifies.

There is exactly one active even mark for n≥4. Its offset e is 1 when
n is odd, 0 for even anchored n, and 2 for even unanchored n. Indeed, offset
1 passes the test, as does offset 2 in the unanchored convention by
coprimality of consecutive positive integers. Pairwise coprimality of active
marks excludes any second even mark.

A candidate mark n-a is odd. If it is rejected at b<a, choose a common
prime p>a/2. Then p divides a-b and 0<a-b<2p, so a-b=p.
This gap is odd: b must own the unique even mark, hence b=e.
Conversely, if a=e+p for a prime p dividing n-e, the same p blocks n-a.
Thus the exact omissions among candidates are e+p for prime divisors of
n-e, subject to the candidate and strict-domain tests.

For odd n the two conventions agree on every candidate a≥4; for even n
the two exceptional prime shifts differ. At n=14, candidate a=5 is
accepted only in the anchored convention, while a=7 is accepted only in the
unanchored one. The strict half-threshold matters: at n=9, a=6, the factor
3 equals a/2 and the anchored scan rejects it.

At exact primorial n=P(Y) with even n and the anchor included, e=0 and all
prime divisors of n are ≤Y, hence every candidate a>Y with a≥4 is forced.
This supplies candidates on the lower strict middle interval, not only
terms from the upper deep-rough test.

## Same-sequence residual

Let P_b(n,L) be the actual selected weight for 0<a<L. Let H(n,L) be
the reciprocal weight of all candidates on L≤a<n, L≥4. Let E_b(n,L) be
the candidate omissions' weight and Q_b(n,L) the selected noncandidate
weight on L≤a<n. The exact partition gives

    S_b(n) = P_b(n,L) + H(n,L) - E_b(n,L) + Q_b(n,L).

The Lean rational bound is E_b(n,L) ≤ K/L, where K counts distinct prime
divisors p≥L-e of n-e. Since (L-e)^K ≤ n-e, the written consequence is
E_b(n,L) ≤ log(n-e)/(L log(L-e)).

At the scale L in #95, Q_b(n,L)=O(1/log log n) **if the written #95 upper
estimate is used**, since every selected noncandidate has a prime factor
≤a/2. Therefore that estimate gives S_b(n)=P_b(n,L)+H(n,L)+o(1) in each
convention separately, with the same convention-free H but the actual
convention-specific prefix P_b. A negative answer requires the two terms
bounded on the same sequence. The low prefix a≤Y cannot be dropped for
arbitrary n. This module does not certify the analytic upper estimate.

## Replay

Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474:
run `lean -DwarningAsError=true research/half-rough-reserve/HalfRough.lean`
with the built Mathlib on LEAN_PATH. The workflow provisions that pair,
then audits all seven declarations and runs both Python modes. No claim
that the new module is included in the root Lean 4.36 build.

`python3 research/half-rough-reserve/check.py` and the same with `-O`:
1,622 strict prefixes, exact gcd references, opposite-inclusion falsifiers,
strict boundary, terminal unit, and finite product controls. Cases up to
P(47) are prefixes only, not a whole-range census.
