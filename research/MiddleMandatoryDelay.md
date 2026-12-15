# Mandatory acquisition: anchor delay, competition, multiplicity

Parent PR91 head 9c88922e117090dd5d12a16e80b9f79e154fa399.
WRITTEN + COMPUTATIONAL. No asymptotic resolution, no priority claim,
no Palomar submission. Core not PURE until exact-head audit passes.

## Exact three-way decomposition

Let n=P(Y), D=floor(sqrt(n-1)), F the singleton-forced middle-owner
primes, a(p) the selected owner, and r(p) the first positive offset
d<=D such that gcd(d,n)=1 and p divides n-d. This is an anchor-only
quantity. Since p belongs to F, r(p) exists and r(p)<=a(p).
For any T>=0 put
  A(T) = sum_{p in F} (1/p-T/r(p))_+
  I(T) = sum_{p in F} (1/p-T/a(p))_+
  C(T) = I(T)-A(T)
  K(T) = E_F(T)-I(T).
The positive part is monotone; hence A<=I. For nonnegative x,y,c,
(x-c)_+ + (y-c)_+ <= (x+y-c)_+ (check both, one, or neither exceeds c).
Induction at each owner proves I<=E_F. Therefore exactly
  E_F(T)=A(T)+C(T)+K(T),
with all three terms nonnegative. C=0 for a prime when r=a;
the contribution to K is zero for singleton owners. These are
sufficient conditions, not converses. The argument applies to any
distinct assigned middle-prime set, not only F. It is not a claim
that eliminating greedy competition preserves F or the greedy set.

## New greedy-independent necessary condition for the positive target

For p>Y let b(p)=min{d>0: gcd(d,n)=1 and p divides n-d}, censored
to infinity if no hit through D. In statements about assigned
primes b(p)=r(p) is finite. Write W_Y(T,lambda) for the sum of 1/p
over Y<p<=D/2 satisfying b(p)<lambda*T*p, lambda>1.
Each assigned middle prime outside this cheap wheel set contributes
at least (1-1/lambda)/p to the individual lower bound on excess.
Thus for every valid assignment sigma,
  E_sigma(T) >= (1-1/lambda) *
     (sum_{p assigned to middle owners} 1/p - W_Y(T,lambda)).
We may replace the right hand side by its positive part.
Every blocking prime is <=D/2 because two odd hits are separated
by at least 2p. The previous written prefix-cover lower bound
gives sum >= c log Y for sufficiently large Y, uniformly in sigma.
Consequently proving W_Y(sqrt(log Y),lambda)=o(log Y) for a fixed
lambda>1 WOULD REFUTE the proposed sublogarithmic excess target for
all assignments. It would NOT prove bounded middle weight. The
weaker W_Y <= (c-eps) log Y along an unbounded sequence also suffices.

This is a new reduction to attack, not an established estimate:
the cheap wheel set depends on n=P(Y) and no selected offsets.
Equivalently, with n=p*m+s, 0<s<p, the first hit is s+j*p
where j is the first nonnegative integer with gcd(m-j,n)=1
(and the resulting offset <=D). For a valid hit m-j>0.
This follows since n-(s+j*p)=p*(m-j) and gcd(p,n)=1.
Thus W is the weighted count of p for which a short backward
cofactor window contains an integer coprime to the primorial.
A random-wheel heuristic is not a pointwise estimate of W.
The previous PR51 cofactor formulation is related; here the
target deliberately omits ownership and asks about seed-only
eligibility. No proof status transferred.

## Falsifier: first repeat need not be private

At Y=19, n=9699690, p=23, first eligible hit and selected owner
are both 61. Its first subsequent eligible hit is 107.
At 107 the blockers are (owner 1, prime 53) and (owner 61, prime 23).
At 199 the only blocker is (owner 61, prime 23). Hence 23 is
mandatory, but not at its first eligible repeat. A scan checking
only first repeats would lose this mandatory prime. Exact gcd
replay from offset zero through 199 verifies the full blockers.
At Y=37, 5497 of 12353 mandatory middle primes have their first
private witness strictly after their first eligible repeat.

## Full finite replay

The materialized prime-incidence scan through Y=37 and a separately
implemented segmented scan returned byte-identical output locally.
Both use the same exact greedy rule; direct gcd selection is
independently checked through 23. All odd anchor-eligible offsets
through D are covered, no sampling, no proper-only restriction.
Bounds in integer units 10^-12, at rational T=2 (not rounded logs).
At Y=37:
  D=2724103; selected middle=137029; eligible rejections=268074;
  F count=12353; mandatory mass in [1.105628784363,1.105628796716].
  A in [0.396460888159,0.396460895904].
  I in [0.525251062557,0.525251071809].
  E_F in [0.574361842373,0.574361861013].
  C in [0.128790166653,0.128790183650].
  K in [0.049110770564,0.049110798456].
  5017 primes have r<a, 7745 have r>2p, 987 share an owner with
  another mandatory prime, max multiplicity 5.
Since sqrt(log 37)<2 and excess is decreasing in T, the lower
bound on E_F(2) also lower-bounds E_F at the intended threshold.
No extrapolation to Y=47 or arbitrary Y from this replay.
The decomposition measures causes on a fixed actual F; changing
the selection would generally change F.

Replay:
  g++ -O3 -std=c++17 research/mandatory_delay.cpp -o /tmp/mandatory_delay
  /tmp/mandatory_delay > /tmp/mandatory_delay.csv
  python3 research/check_mandatory_delay.py /tmp/mandatory_delay.csv
  python3 -O research/check_mandatory_delay.py /tmp/mandatory_delay.csv
  lean -DwarningAsError=true research/MiddleMandatoryDelayCore.lean
C++ exit 0 on both local implementations; the committed materialized
implementation reproduces the ledger. The separate checker contains
positive/boundary/exact gcd falsifier/owner-coupling perturbation
controls and uses explicit raises. Local Lean executable unavailable.
Core only proves scaled arithmetic and specified gcd identities;
not the actual trace or analytic statements. CI exact head required.

## NEXT_FLIP

Attack W directly with an arithmetic pointwise bound on short
primorial-coprime backward cofactor windows, or falsify that bound.
If this route cannot yield a positive deficit versus the uniform
prefix-cover lower bound, prioritize A(T) for the actual mandatory set.
Do not promote any conditional as resolution. Clone plan only:
use anchor-versus-competition decomposition in other greedy
reservation systems with an immutable initial constraint.
