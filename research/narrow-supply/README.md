# Narrow candidate supply: a direct owner-count lower bound

PURE finite theorem in NarrowSupply.lean, not a full divergence claim.
At the actual strict anchored ledger of n, take distinct offsets in
[D,D+L), all <= B, with nonunit marks coprime to n and every prime
factor >= L. If n <= L^(K+1), their number is at most K times the
number of distinct positive owner events through B.

Proof: coverage assigns an earlier-or-equal prime, and anchor
coprimality ensures its owner is positive. Distinct close offsets
cannot share a prime >= L, since that prime would divide their
positive gap < L. For each owner the distinct assigned primes have
product dividing n-a, by coprimality; K+1 such primes would give a
product >= n. Group the rows by the actual acquisition time. This
is an owner-independent candidate supply criterion, not a claim that
the candidates themselves are selected.

The width restriction is essential to the distinct-prime argument:
n=22, marks 15 and 9, both coprime to n and both 3-rough, share 3
at offsets 7 and 13. Anchor coprimality is essential to positive
payment: for n=18, the mark 12 can be paid by the anchor.
The replay includes actual delayed candidates, e.g. n=5, d=3
paid by p=2 at offset 1. Thus this is not just the rough-forced lemma.

Exact residual wall: the supply of these candidates at a single
endpoint, or sharper owner capacity, must be established at enough
scales to make the distinct-owner reciprocal integral diverge.
A naive count ~ L/log L with capacity K ~ log n/log L yields only
~ L/log n, hence at most a constant-order lower-bound mechanism
after dyadic integration. No density-to-pointwise transfer.
PR #93's integral adapter is not assumed/imported. No registry claim.

Replay: bash research/narrow-supply/check.sh (Lean 4.36.0).
113866 interval checks, 70875 delayed incidences, 25 tight nonempty
instances in the finite test n=3..400. No asymptotic extrapolation.
