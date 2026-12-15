# Cofactor wheel amplification

PURE finite pointwise results from the merged AcquisitionFixedPoint
ledger. Independent extension of PR #116's quarter-rough rule, and
related to PR #119's first-round criterion. No proof status inherited
from either open PR.

For an eligible d, factor n-d=p*c. A positive earlier eligible
occurrence of p exists exactly when there is j>0 with jp<d and
gcd(c+j,n)=1. Thus it is sufficient to eliminate all such cofactor
strides for every prime divisor. If W divides n, every integer
1..H divides W, and c=1 mod W, then each j=1..H-1 is eliminated
by the divisor j+1 of both c+j and n. For factors p<d, the
conditions d<=Hp and c=1 mod W therefore force acceptance.
No fixed value of H is assumed.

The theorem unbounded_amplification proves for every K,N an endpoint
n>=N divisible by every integer 1..K+2 and a genuinely composite
forced mark at d with a prime divisor p satisfying Kp<d.
Construction: H=K+2, W=H!, p>W+N+H prime by Euclid,
s=W-(Hp mod W), d=(K+1)p+s, c=1+W*d!, n=p*c+d.
Here p does not divide d; c has no prime factor <=d. Thus p is
the only possible small prime, and its cofactor passes the wheel.
This refutes any fixed-factor roughness cutoff as a complete
description of forced marks. It does not prove that the forced
mass of such marks diverges: the factorial height is extremely
large and the theorem constructs only one mark per endpoint.

A necessary constraint on this special cofactor template is also
proved: two factors whose complementary cofactors are 1 mod W
are congruent mod W. In particular two distinct such primes
cannot both be less than W. This restricts any subsequent sieve
argument; it must not assume independence of the cofactor events.

Exact remaining wall: establish a pointwise lower bound on the
reciprocal mass of the general first-hit cofactor minorant, or
derive a different direct owner-weight bound. Neither existence
of arbitrary amplification nor fixed-scale gain suffices. No
claim of full #460 resolution, priority, or external submission.

Replay: bash research/cofactor-wheel/check.sh.
