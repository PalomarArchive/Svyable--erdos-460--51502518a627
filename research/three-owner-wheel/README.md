# Three-owner wheel: a height-free charging falsifier

Base: f1f50e81bb4cd59aa74103974ea60395b4770859.
Toolchain: leanprover/lean4:v4.36.0. The exact anchored Greedy from
research/AcquisitionFixedPoint.lean is imported, not replaced.

## Clean-room derivation

For 0 <= a < d <= D < n, a common prime of n-a and n-d divides
d-a <= D. Thus coprimality edges, and by induction the entire greedy
prefix, depend only on n modulo the primes <= D. This is a necessary
sanity check, not a claim that any cheap prefix can extend to cheap
full weight.

If S(n) <= C, let t_p be the selected owner of prime p <= n.
It exists because the offset n-p either is selected or is rejected
by an earlier mark divisible by p; p|n gives owner 0. At positive
owners the distinct owned prime product divides the owner's mark.
Consequently
  sum_{p<n, p prime, p does not divide n} log(p)/(n-p)
      <= C log(n).
Indeed t_p <= n-p, and at each owner a>0 the sum of log(p) over
its owned primes is at most log(n-a). This is a necessary same-n
whole-history constraint, not a divergent lower bound.

Now fix any prime b>=5 and D>=b. Prescribe the three-owner wheel:
  n=0 mod q for prime q<b;
  n=1 mod b;
  n=b mod q for prime b<q<=D.
Let Q_D be the product of the primes <=D, and z its canonical CRT
residue. Choose the least n=z+k Q_D strictly above max(N,D^2).
Then n<=max(N,D^2)+Q_D, and n-b is divisible by the product of
all primes in (b,D]. Thus the height is real, not a free parameter.
For fixed b the latter product is exp((1+o(1))D) by the prime
number theorem (written use only). This construction does not
control a prefix extending to any fixed positive power of n.

The anchor rejects every offset strictly between 1 and b, and
1 and b are actually selected. After b every prime <=D already
has an actual owner. Therefore a later offset d<=D is selected
iff its mark has no prime factor <=D. In particular d-b must
be b-smooth: any larger prime factor of d-b would divide n-d
and n-b and would reject d. This uses real greedy chronology.

## Written weighted falsifier (analytic part not kernel checked)

For fixed b the selected prefix through D is uniformly bounded:
  W_D <= B_b = 1+1/b+product_{q<=b prime}(1-1/q)^(-1).
This follows from the preceding injection d -> d-b and the
convergent geometric-series product over the finite set of primes
<=b. No estimate uniform in b is required.

Take p>b prime satisfying the fixed reduced congruence class
  p=-b mod q for every prime q<b,
  p=-1 mod b.
Such a class exists modulo the primorial through b by CRT and is
coprime to that modulus. Its reciprocal-prime sum diverges by the
classical reciprocal-prime theorem in reduced arithmetic progressions
(e.g. Mertens' theorem for arithmetic progressions, a consequence of
the prime number theorem in arithmetic progressions). This standard
analytic input is used on paper, not imported in ThreeOwner.lean.

For d=b+2p<=D the small q<b do not divide d, and b does not divide
d-1 (its residue is -3 modulo b). The finite theorem quarter_row
therefore says:
* b is actually selected and d is rejected;
* d is anchor-coprime;
* p divides n-d, and every other prime divisor exceeds D;
* every prime divisor q of n-d satisfies d<4q.

The rows are distinct and each 1/(b+2p)>1/(3p). For any fixed b
and C,N, choose D large enough that these rows alone have total
weight greater than C*B_b (or any prescribed positive number),
then choose the actual CRT endpoint above. Thus the ratio of
quarter-rough rejected reciprocal mass billed to this single
positive owner b to the *entire selected prefix* is unbounded,
even with b arbitrarily large, b the first missing prime, and
all smaller primes dividing n. All displayed rows exceed 3b.

This falsifies any height-free upper transfer depending only on
b, including a universal constant multiplier, for arbitrary
primorial-divisible endpoints. It is not a bounded full-weight
sequence, not a counterexample to #460, and not a statement about
exact primorial endpoints. The CRT height cost above is why the
remaining tail cannot be dismissed. The elementary harmonic
bound on that tail alone does not stay bounded.

## Comparison after the clean-room derivation

#111 pinned 4f3bfa490424ed1583428e233284e1d6a54e70de:
quarter-rough rejection and cubic-band uniqueness.
#122 pinned 5b675c136e17baf956dd2b83e941c60b3bca85b7:
per-owner wheel exclusions, 12-spacing, and product bound.
The construction here puts arbitrarily large *weighted* mass on
an actual owner beyond an arbitrarily long initial wheel, so those
local constraints cannot yield a height-free bound on arbitrary
wheel-divisible endpoints. Their exact-primorial and cubic-range
claims are not refuted. The positive owner and all its predecessors
are forced by the scan, not a feasible abstract assignment.
Compared with the earlier owner-1 construction, the owner is
now b, the first prime absent from n. No novelty or priority claim.

## Certification and next flip

Lean 4.36.0 core-only; actual parent imported at pinned base.
Seven named standard-axiom audits, exit 0, warnings as errors,
zero admissions. Includes a kernel fixture n=2263266, b=5, d=19,
and congruence boundary controls. Independent direct gcd and
prime-event replays in normal and optimized Python.
No full Lake build; dedicated exact-head CI replays the actual
research module and its parent. No merge or external submission.

Next flip: prove a genuinely height-dependent weighted transfer
at a specified growing cutoff that survives this wheel, or use
actual first-hit forced mass. To refute full #460 by this family
one would still have to bound the entire remaining tail on the
same endpoints; no such estimate is proved here.
