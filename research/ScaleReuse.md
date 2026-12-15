# Multiscale reuse in the anchored middle

The two Lean files use the strict anchored greedy history from
[AcquisitionFixedPoint](AcquisitionFixedPoint.lean). Both estimates hold
at one endpoint. Write S for the full positive selected weight and W for
a sum of reciprocal offsets. All logarithms below are integer base two.

## An upper bound with no disjointness requirement on targets

For an earlier positive selected offset a and a prime p dividing n−a,
the later hits occur at d = a + pj with j ≥ 1. Set

    m = floor(p log₂(p) / (L a log₂(n))).

At n ≥ 2, L ≥ 1, let R be the union of all hits below n with j < 2^m.
Then [remote_budget](ScaleReuse.lean) proves L W(R) ≤ S. This includes
overlapping targets, repeated use of the same prime and multiple primes
belonging to the same owner. No sieve or distribution hypothesis enters.

The entire contribution of a progression through those slots is at most
m/p by dyadic summation. The sum of log₂(p) over distinct primes
dividing n−a is at most log₂(n−a), by multiplying the prime divisors.
Thus the cost for one owner is at most 1/(La). The proof sums all
incidences before passing to the union.

For a direct comparison keep all anchor-eligible offsets whose every
earlier positive blocking witness has j < 2^m. Denote their weight in
any region E by V(E) and the selected weight there by G(E).
The theorem `local_sandwich` gives

    G(E) ≤ V(E) ≤ G(E) + S/L.

The actual earlier history is used throughout. Recomputing that history
after deleting conflicts would be a different process. Taking the full
range and L = 1 gives `divergence_iff_local` with all endpoint quantifiers.

## What a bounded-cost sequence would require

Let T be any family of anchor-eligible offsets such that d ≤ p^(k+1)
for every prime divisor p of n−d. A witness is a positive selected a < d
and prime p dividing both n−a and n−d. Call a witness early if

    2 k L a log₂(n) ≤ p.

Then j < p^k ≤ 2^m. Thus the mass with even one early witness is at most
S/L. Theorem `middle_split` bounds the weight of T outside the rejected
targets having a witness and **only** late witnesses by (1+1/L) S.
For k = 2 the test includes all eligible marks whose prime divisors are
at least the cube root of d. On a bounded-S sequence, any diverging
supply of such targets must therefore concentrate on all-late rejections.
The theorem controls neither their supply nor the all-late portion.

## A counterexample to unrestricted reuse control

Fix any prime p, let F = p!, B = F+1, x = B^m, A ≥ 2 and n = x^(2A).
Consider

    d_i = 1 + B(p + Fi),    x ≤ i < 2^k x.

These offsets are coprime to n. Modulo any prime q ≤ p, n−d_i is
congruent to −p, so the least prime factor of n−d_i is exactly p.
Offset 1 is selected, owns p and is the first blocker. All these
targets are rejected, even though each passes the anchor.

Put H = d_1. For any natural C, set k = 2HC. As soon as m ≥ H + k,
all displayed d_i lie in [x,x²). Each doubling of i contributes at
least 1/(2H), giving rejected weight at least C. The theorem
[linear_reuse](MiddleReuse.lean) is uniform in A. In `moving_band`,
A = m places these targets above every fixed power of log n and below
every fixed positive power of n as m grows for fixed p. Lean proves
the exact power inequalities n ≤ d^(2m) and d^m < n.

These targets share a prime. They do not form a packing, and for fixed
p they eventually fail the roughness test above. The construction
disproves a uniform bound on unrestricted rejected weight even for
one first blocker in this moving band. It supplies no upper bound on
the full selected weight and does not decide Erdős 460.

## Verification

Run `bash research/check-scale-reuse.sh` with the pinned Lean 4.36.0
and leanchecker on PATH. The script builds the five modules in an empty
output directory, audits the reported axioms, independently replays
each module and runs the exact Python regressions.
