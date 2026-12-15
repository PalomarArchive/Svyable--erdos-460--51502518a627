# Clean-room falsifier: unbounded mandatory quarter-rough fanout

**Scope:** one local charging/CRT-stability falsifier, not a resolution
of Erdős #460. First pass from the strict anchored rule, before opening
the requested drafts. No novelty claim. Main base pinned at
f1f50e81bb4cd59aa74103974ea60395b4770859; the merged
AcquisitionFixedPoint.Greedy and selected are used literally.

## Definition and sanity

S includes anchor 0; the reciprocal sum S(n) excludes it and includes
only positive offsets < n. For n,m>D, any prime shared by marks at
a<d<=D divides d-a and is <=D. Also p|n-a iff n%p=a%p for a<=n.
Consequently congruence at every prime <=D determines the exact
whole greedy prefix by induction. Lean: prefix_residue_eq.
A common prime between two anchor-eligible positive marks for even n
divides an even difference and is odd, so 2p divides their gap.

## Backward attack and failure

Let Q_n consist of positive anchor-eligible offsets a<n such that
a<4p for every prime p|n-a (quarter-rough). On an even anchor, every
rejected member has a positive earlier selected owner b, and a
witness prime p with a=b+2p and 2b<a. The anchor cannot block these
rows; an even positive gap is a positive multiple of 2p, and a<4p.

Assign one witness to each such rejected row. Let K_b count rows
assigned to positive selected b. Distinct rows assigned to one b
have distinct witness primes. In the SAME endpoint, for any finite
subset Q of Q_n,

    sum_{a in Q} 1/a <= S(n) + (1/2)*sum_{b selected positive} K_b/b.

In particular S(n)<=C forces any divergent quarter-candidate supply
to be explained by diverging aggregate reciprocal fanout. A uniform
bound K_b<=K would give candidate weight <=(1+K/2)C. This is a
conditional contradiction mechanism only: no uniform divergent
quarter supply is proved. Product of assigned distinct witness
primes divides n-b and p>b/2. For b>2 this gives
K_b*log(b/2)<=log(n-b). This is consistent with the construction
below and does not bound the weighted average uniformly.

## Exact falsifier (written analytic existence, finite Lean core)

For every integer K>=1 and every fixed wheel level Y, there exist
arbitrarily large even endpoints n,m and a prime offset b with the
following properties. Put D=3b-1. Both n,m>D^2; n and m are divisible
by every prime <=Y. Their residues at primes <=D are equal except
at b, where n%b=2 and m%b=0. The edit deletes exactly the single
anchor-eligible vertex b and changes no positive-eligible collision
edge among the other vertices through D.

There are K DISTINCT positive offsets a_i=b+2p_i, b/2<p_i<b,
all quarter-rough at n, all rejected at n with b their UNIQUE
earlier selected blocker and p_i their UNIQUE possible blocking
prime. The owner b is actually selected at n. At m it is anchor
blocked and all a_i are genuinely selected. Hence the mandatory
rejected-row reciprocal mass on this one owner obeys

    b * sum_i 1/a_i > K/3.

Thus no absolute constant can bound that mass by constant/b on all
even anchored endpoints, even for arbitrary fixed wheel levels and
strict-middle rows. Likewise a one-vertex CRT deletion has unbounded
gained mass relative to its direct deleted cost. This does NOT
assert unbounded net increase, since further old selections may
be lost; the explicit fixture has positive net increase.

### Construction (written; uses classical PNT in fixed APs and CRT)

Fix K,Y and let W be the product of primes <=max(3,K+1,Y).
Choose an arbitrarily large prime b=1 mod W. Choose K distinct
primes p_i in (b/2,b) all in the fixed reduced residue class
2 mod 3, 1 mod every other prime dividing W. Existence follows
from the prime number theorem in arithmetic progressions for
each fixed W: the class has asymptotically positive prime count
in (b/2,b), tending to infinity. No varying-modulus assertion.
Take b larger than the wheel, and a_i=b+2p_i, D=3b-1.

Prescribe residue 0 at all wheel primes. None divides b or a_i:
mod 3 the a_i are 2, and mod other wheel primes they are 3
(except at 2, where they are odd). At each p_i prescribe b mod p_i.
This is nonzero, and no p_i divides n-a_j for j!=i, since
p_i does not divide 2p_j. At b prescribe 2 (nonzero, even);
a_i mod b=2p_i-b is positive odd. At every remaining prime
l<=D choose a residue different from b and all a_i mod l.
There are at most K+1 forbidden residues and l>K+1, so this
is possible. This makes the complete set of prime divisors
<=D of n-b precisely {p_i}, and of n-a_i precisely {p_i}.
Every b and a_i is anchor-eligible: any common anchor prime
would divide the offset and be <=D, and p_i is not an
anchor divisor. The same statements for a_i hold after
changing the residue at b to 0.

Let M=product of primes <=D. For each of these two CRT
representatives r,r' in [0,M), choose n=M+r, m=M+r'.
Then M<=n,m<2M. As b tends to infinity, log M=theta(D)~D
by the ordinary PNT, so n,m>D^2 and D^3<64n eventually.
These are actual integers and lie BELOW the cubic scale.
Not exact primorials (p_i and b are omitted from the
anchor in n); fixed wheel divisibility is not primorial equality.

The owner b is forced: any positive earlier selected blocker
must be odd and share p_i, requiring a gap >=2p_i>b, impossible.
The anchor is already excluded. At target a_i, p_i is its
only prime divisor <=D. The only possible positive earlier
eligible colliding offset is b, since the gap is an even
multiple of p_i and a_i<4p_i. Thus a_i is rejected in n
with its unique earlier selected blocker. At m, b is rejected
by the anchor (b|m); the same unique possible positive
predecessor is absent, so a_i is selected. All other prime
divisors of either target mark exceed D>=a_i; the one small
factor p_i satisfies a_i<4p_i. This verifies the full
quarter-rough hypothesis, not only a size condition on a
chosen blocking prime.

All positive anchor-eligible offsets are odd. The only odd
multiple of b through D<3b is b. Since only the anchor status
of b changes, the new eligible vertices are precisely the old
ones minus b. Old residue 2 at b has at most one odd hit in
the prefix: b+2 (next 3b+2>D). New residue zero likewise
has one odd hit. Hence no positive collision edge can use b
in either graph. All other primes <=D have identical residues,
and larger primes cannot divide a positive gap <=D. This is
exactly deletion of ONE vertex from a common chronological
collision graph, not an abstract arbitrary graph realization.

Since a_i<3b, sum_i 1/a_i>K/(3b). K arbitrary proves the
falsifier. Wheel spacing and height remain satisfied; this
does not refute the exact-primorial-specific aggregate lemma.

## Actual bounded-subsequence attempt and tail accounting

For n_D=M_D=product of primes <=D, all offsets 2..D are
anchor-rejected, while offset 1 is selected. Thus this explicit
increasing-on-prime-levels sequence has prefix weight exactly 1.
The CRT height is log n_D~D, not log n_D~log D. To bound the
ENTIRE strict remaining tail by a constant, use at least all
anchor eligibility constraints. For z=floor(sqrt(log D)),
let V=product_{p<=z}(1-1/p), W_z=product_{p<=z}p. For large D,
W_z<=z^z<=sqrt D; V<=1/H_z<=1/log(z+1), since the reciprocal
Euler product includes every integer <=z. In any interval
of A consecutive integers, at most A*V+W_z are coprime
to W_z by full-period counting. Every positive selected
offset is coprime to n_D, hence to W_z. In dyadic slices
[D*2^j, D*2^(j+1)), intersected with a<n_D, the reciprocal
sum is at most V+W_z/(D*2^j). Summing all slices bounds
the ENTIRE remaining strict tail by

    (1+ceil(log_2(n_D/D)))*V + 2*W_z/D
       = O(D/log log D).

This elementary bound is not uniform. Even if improved,
one needs a constant total selected-tail bound to refute
#460; no such bound obtained. The estimate is an upper
bound, not a lower bound or proof the sequence fails.
For the paired CRT construction above, no bounded prefix
cost was asserted as K grows, let alone a bounded full tail.

## Compare only after clean-room first pass

Read requested PR111 at 4f3bfa490424ed1583428e233284e1d6a54e70de,
research/quarter-rough/README.md and QuarterRough.lean, and PR122
at 5b675c136e17baf956dd2b83e941c60b3bca85b7,
research/owner-wheel/OwnerWheel.lean. Their Quarter(n,a) is
forall prime p|n-a, a<4p. PR111's selected predecessor
geometry and cubic uniqueness require 64n<=a^3 and a^2<n;
our examples satisfy a^3<64n and a^2<n. PR122 OwnerTarget
is p prime, 0<b, b+2p<n, p|n-b, Quarter(n,b+2p).
Its 12-slot bound for 3|n and the twin-cofactor restrictions
hold in our construction. No assumption of exact primorial
or their upper cutoff crosses. What is new relative to
these two pinned drafts: unbounded MANDATORY reciprocal
fanout is realizable by actual integer histories (not just
allowed by the spacing/product relaxation), and a single
anchor edit realizes the opposite status at all targets.
Does not overturn cubic uniqueness, does not prove or
disprove the exact-primorial aggregate estimate, does not
use or identify forced T or lower+deep with the full S.

## Lean / replay

Core Lean 4.36.0, pinned main AcquisitionFixedPoint import.
fanout_certificate verifies actual owner selection, target
rejection, unique earlier selected blocker, quarter roughness,
and target selection when the blocker is absent at a second
endpoint, from finite arithmetic hypotheses. The concrete
n,m through D=89 are kernel-checked (scan_correct relates
scanPrefix to actual Greedy). witness_small_divisors,
witness_quarter_rough, witness_anchor_coprime and
witness_actual_unique_blocker certify concrete scope.
witness_gain checks the positive cross-multiplied exact
reciprocal inequality. No native_decide, admissions or custom
axioms. PNT/AP, CRT existence/height, general family and
analytic tail estimate are written, not formalized in this file.

Final Lean source SHA256
12069f94330639581216feed5104c489dc7cf05fcd4338c91ef459544245e100
and git blob 4ad58561696c7dd7eb5f8308df5a708d723dac82
at source commit 1ed81d9df65c9f3e069838eb938b0f94675b9dcc.
15 named axiom audits standard only, warnings-as-errors exit 0.
Independent exact checker commit 5c634b89d472ef204634c7f61fdc3f1651197592.
Fixed witness b=31, p_i=17,23,29, D=89:
n=39666130019598707786841932134385868,
m=25098191437967563766120634894843678.
Old trace [0,1,5,7,11,13,17,25,31,49,55];
new [0,1,5,7,11,13,17,25,49,55,65,77,89].
Net increase 101488/13808795.
No global minimality claim. Exact gcd and factor-event replays,
pure candidate deletion, unique small divisor and strict middle
tests for K=1..5. With b=541, K=5 the gained target mass is
>2.11 times the deleted owner's reciprocal cost.
Replay in checkout:

    cd research
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
    LEAN_PATH=. lean +leanprover/lean4:v4.36.0 -DwarningAsError=true QuarterFanout.lean
    python3 -O quarter-fanout-check.py

No full Lake build or independent referee review. No merge,
external submission or solved-status change.

**Exact missing implication:** a global same-endpoint weighted
fanout bound along bounded-S histories (with a divergent
candidate supply), or an entirely different argument; local
uniform per-owner pricing is false. Neither exact alternative
for the complete S(n) has been established.
