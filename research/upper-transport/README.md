# Upper-band local transport and synchronized block criterion

**Written conditional reduction, Lean-certified finite transport, exact finite
regression. Neither pointwise divergence nor a bounded subsequence is proved.**

Base main: 70d833df35c76fa355398c5545412ef413c5ec8b.
Read-only analytic input: PR #95 at 01562f192be3827fefe0bb5c4ba46e06945653c9,
research/UpperBand.md (blob 9a1439370993c1eebf441d2ec9c1053ca154c60c).
Its PR body cites an older head; the current immutable file is the input here.
Also main research/Escape.md's written uniform dyadic shell bound.
Neither analytic argument is kernel-certified by this branch.
Orientation: unsolved-math-lab AGENTS.md (eebab78d37ce71e6f76205db73c878e99fa89ea7),
docs/problems/erdos-460.md and formal-conjectures AGENTS.md. No SOUL.md
found at the root of either repository or target repo. The problem note
is stale on provenance; use the strict finite definition below, not its
speculation about historical resolution. No external submission.

## Exact specification

Fix b in {false,true}. B_b(n) scans offsets a=1,...,n-1, accepting
a iff gcd(n-a,n-e)=1 for every previously accepted offset e; if b=true,
also require gcd(n-a,n)=1 (unweighted initial anchor 0).
Neither a=0 nor a=n contributes. W_b(n)=sum_{a in B_b(n)} 1/a.
This agrees with Finite.lean's mark convention via m=n-a:
pairwise coprimality gives the forward implication of the recursive
acceptance iff, and the maximality clause its converse. For each convention
the recursion is unique by induction in a. Lean uses this exact iff
directly; the equivalence to the imported Mathlib predicate is written.
No transfer of rough/proper labels under the existing adjacent convention shift.

Let X=log n, W=X^(2/3)(log X)^(2/3),
L(n)=ceil(exp(2W)), D(n)=floor(sqrt(n-1)), F(n)=floor(X).
Define
  B_low,b(n)=sum_{a in B_b(n), a<L(n)} 1/a,
  U(n)=sum_{L(n)<=a<=D(n), P^-(n-a)>F(n)*a} 1/a.
P^-(1)=infinity. Empty slices cost zero. We use these scales only at
sufficiently large n so that 2<=L(n)<=D(n)<n and F(n)>=2.
At n=P(Y), Y<L(n) eventually and B_low,true=1+weight(Y<a<L(n)).
The high tail a>D(n) is O(1) by the written Escape.md dyadic sieve.
PR #95 yields, for either convention, with nonnegative error,
  W_b(n) = B_low,b(n) + U(n) + O(1).                (1)
The upper middle slice alone differs from U(n) by O(1/log X).

## Geometry: align marks, not offset labels

For endpoints n and m=n+h, a positive mark n-a is the SAME mark
m-(a+h). For any 1<=a<n and 0<=h<=a, if this mark has no prime
factor <=2a, then it is rough at offset a+h and is selected there.
Conversely a mark rough at a+h is rough at a, hence selected at n.
A rough positive mark is forced: any common nontrivial divisor with
an earlier translate divides the positive gap <= the offset, including
the anchor test. The unit is always rough. Thus, on aligned slices
[A,D] and [A+h,D+h], h<=A, disagreement of selected memberships can
only occur in the fringe at the endpoint where the mark was selected.
Here fringe means P^-(mark)<=2*(its own offset). This does not assert
membership equivalence or a global change of convention.

Write V_b(n;A,D) for selected weight on that closed slice and
E_b(n;A,D) for its selected fringe weight with factor cutoff 2a.
At the later endpoint allow a separately specified convention c, though
the block criterion below keeps b fixed. Directly summing gives

  V_c(n+h;A+h,D+h) <= V_b(n;A,D) + E_c(n+h;A+h,D+h),
  V_b(n;A,D) <= V_c(n+h;A+h,D+h) + E_b(n;A,D)
                 + sum_{a in B_b(n) cap [A,D]} h/[a(a+h)].   (2)

For the first direction, later-only selections are charged to the later
fringe; shared terms get smaller weight. For the reverse, earlier-only
selections are charged to the earlier fringe, shared terms lose the
displayed weight. Charging all earlier terms for distortion only enlarges
the bound. No assumption on unique blockers. This is the finite theorem,
certified using a common positive integer denominator for exact rational
weights. The finite theorem accepts any list with the stated band
constraints; choose the duplicate-free integer interval for the application.

## Written conditional analytic theorem: upper band is locally flat

Assume the uniform estimate in #95 and the uniform dyadic shell estimate
in Escape.md: for any pairwise coprime selection, a dyadic offset shell
[A,2A] with A>=2 costs O(1/log A). Including both endpoints changes this
by at most O(1/A), so the same bound holds. Then, uniformly for integer
0<=h<=L(n) and either choice of b,c,

  |U(n+h)-U(n)| = O(1/log log n).                          (3)

In fact, for every fixed K>=1, uniformly for 0<=h<=L(n)^K,

  |U(n+h)-U(n)| = O(1+log K).                             (4)

For fixed K the implied constant can be absolute for sufficiently
large n depending on K; the stronger small-shift estimate (3) is the
useful case. Proof: m=n+h, A=2 max(L(n), L(m), h), D=D(n).
Since h<=L(n)^K=n^o(1), we have m/n=1+o(1), L(m)/L(n)=1+o(1)
(the smooth function W(log n) has increment o(1)), and A+h<D.
Also D<=D(m)<=D+h. Use (2) on [A,D] and [A+h,D+h], both inside
the strict positive ranges. Both lower endpoints are >= their own
L, so #95 bounds each E by O(1/log X), since 2<=F at each endpoint.
The weighted distortion in (2) costs, by the shell estimate,

  sum_{a selected, a>=A} h/[a(a+h)]
    <= sum_{j>=0} (h/(2^j A))*O(1/log(2^j A))
    = O(h/(A log A)).

Replace the aligned slices by their actual upper middle slices:
the earlier lower strip [L(n),A) and later strip [L(m),A+h)
each cost O(1/log L) if h<=L(n), since A+h=O(L(n)).
For fixed K and h<=L(n)^K, the strips cost
O(1/log L + log(log(A+h)/log L))=O(1+log K), by summing the dyadic
shell bound. At the top, the later extra strip (D(m),D+h] costs
O(1/log D); it is within one dyadic shell for large n.
The earlier upper endpoint is already D. Finally replace each selected
upper slice by its arithmetic deepBand U using #95 at its OWN endpoint.
This adds O(1/log X), not an assertion of identical thresholds.
Since log L grows faster than log X, this proves (3)-(4).
No average over starting integers, no use of profinite covariance, no
conditional independence of actual owners.

## Exact same-sequence block criterion

Choose a sufficiently large integer n_0 and let n_{j+1}=n_j+L(n_j).
Let I_j=[n_j,n_{j+1}) intersect the positive integers. For an arbitrary
fixed candidate set C of unbounded positive integers (all integers or
exact primorials, or any other prescribed set), discard empty I_j cap C.
Define
  K_j = min_{n in I_j cap C} B_low,b(n) + U(n_j).
The minimizer exists because the nonempty block is finite. By (3), the
minimum over the SAME candidate block of B_low,b(n)+U(n) equals
K_j+O(1/log log n_j); by (1) its minimum full W differs by O(1).
This gives the following precise conditional equivalences:
  W_b(n)->infinity as n->infinity in C iff K_j->infinity on nonempty blocks.
  exists M finite, arbitrarily large n in C with W_b(n)<=M
    iff K_j is bounded on infinitely many nonempty blocks.
For the negative implication pick the actual lower-band minimizer in
each such block; (3) transports the upper bound to THAT endpoint.
For the positive implication apply the same two-sided bound to all
n in the block. The full-sum tail is bounded and nonnegative.
For C the primorials in the anchored convention, replace B_low,true
by 1+weight(Y<a<L); the constant does not affect the flip.

This is a spatial localization of the unresolved synchronization,
not a proof of either alternative. It reduces the need to compute the
upper quantity at every candidate; one sample per block suffices.
It does not permit minimizing lower and upper on unrelated blocks,
or moving an exact-primorial candidate to a nonprimorial. Conditional
on #95, a uniform divergent upper local average on these blocks
would also suffice for all-n divergence, but no such lower bound is
proved. The known local normal-order estimates concern smaller offsets
and do not supply this upper average.

## Certification and falsifiers

Transport.lean: core-only Lean 4.36.0, no Mathlib imports or admissions.
Nine named axiom reports; only propext, Classical.choice, Quot.sound.
The core uses all divisors d>=2 rather than a minFac API; for positive
marks this is exactly the prime cutoff test (every nontrivial divisor
has a prime divisor no greater than itself). It certifies strict bounds,
force in either recursive greedy convention, both weighted transfers,
the exact scaled reciprocal distortion, and the finite block-minimum
inequality with a realized minimizer. The analytic estimates and the
real/asymptotic application remain written. The kernel doesn't prove (3).

check.py: two independent actual scans (gcd and prime-factor), exact
Fractions, 298 scans, 1,022,232 aligned rows, 70,620 weighted slices.
Nonvacuous disagreement counts: earlier-only 32,751, later-only 23,007.
Falsifier for h<=a: anchored n=6, a=1 (mark 5), h=5, later offset 6
at n=11 is rejected. Falsifier for replacing 2a by a: anchored n=5,
a=2 (mark 3), h=1, later offset 3 at n=6 is rejected by anchor.
Unit, strict cutoff equality and empty slices checked. No evidence
about the asymptotic regime is inferred from these finite tests.
Reproduce: bash research/upper-transport/replay.sh.
Exact-head CI required; no merge.

Residual (one clause): prove K_j diverges uniformly on all nonempty
blocks, or exhibit infinitely many blocks with bounded K_j and their
actual lower-band minimizers.
