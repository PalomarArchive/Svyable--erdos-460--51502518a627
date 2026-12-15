# Opposite outcomes with the same owner conditions

**Written theorem.** Specify arbitrary endpoint residues r(q) mod every prime
through Z>=2. There exist two extensions to all primes. For either extension,
the anchored greedy prefix through D is defined by any n>D realizing the
residues through D. It is independent of the lift. Both extensions have:

* Infinitely many selected offsets. Every prime above Z has its first
  nonnegative residue selected, so it is claimed immediately.
* For **every** selected b, including 0, and **every** reduced progression
  a mod h, the primes p>b in that progression with r(p)=b have divergent
  reciprocal sum. These are actual canonical owners on every sufficiently
  long realizing prefix.

On one extension the total positive reciprocal weight is finite. It can
be kept within any epsilon>0 of the weight obtained by setting all new
residues to zero. For an all-zero seed this gives at most 1+epsilon.
On the other extension even the ordinary forced rough weight diverges.

Consequently even a finite menu of rational centres fails to capture
all cheap profiles. Choose a selected b different from every centre.
For every prime owned at first hit by b, except finitely many numerator
or denominator divisors, the endpoint disagrees with **all** those
centres simultaneously. The missing primes have divergent reciprocal
mass in every reduced progression.

This separates the two questions left by [#216](https://github.com/Svyable/erdos-460/pull/216).
It extends the two-owner construction of [#153](https://github.com/Svyable/erdos-460/pull/153).
No historical priority claim. Neither profile bounds S(n) after the
realized prefix. The full Erdős #460 alternative remains open here.

## Finite statements in Lean

Profile.lean proves prefix stability directly from the strict anchored
Acquisition.Greedy rule. A common prime divides the gap. A row avoiding
all specified classes through its index is forced. When each such prime
has an active first residue, this condition is exact.

For a batch of primes P, reserve primes Q and a threshold M, require an
earlier selected blocker of each product pm<=D, p in P and 1<=m<=M.
Different products may use different owners. Let H(E,M) sum 1/m over
M<m<=D supported on E, and W(E) count only actually selected positive
offsets <=D supported on E, with reciprocal weights. Write w for prime
reciprocal mass and E'=E union P union Q. The verified inequality is

    W(E') <= W(E) + w(Q) H(E',0) + w(P) H(E',M).

Indeed any new selected offset has a Q factor or a P factor with
cofactor above M. The Cartesian products may overlap. The proof uses
integer weights floor(K/d) and multiplies the left side by K. For
exact reciprocals take K divisible by all integers through D and all
listed factors. The product inequality only requires each listed
factor to divide K, even if some products exceed D.

Transfer.lean telescopes this at **one final endpoint and cutoff**.
If the final support contains every prime <=D not dividing n, every
selected offset is counted. The lemma install verifies the prescribed
blockers and canonical ownership. release_bound gives the opposite
direction, forcing c*p for c=1 or 2 when an independent list avoids the
old residues and no listed q divides c*p-1 for any listed p.

## Construction on paper

All unspecified primes in a completed interval get residue 0. Never
revise an earlier choice. An actual lift is Q_D+r_D for Q_D the
primorial through D and 0<=r_D<Q_D the CRT representative. This gives
increasing lifts along increasing prime cutoffs. At any stage we may
enlarge the cutoff by assigning a finite interval to an offset b already
selected, provided every new prime exceeds b. This does not change b.
Offsets 0 and 1 are always selected.

Enumerate all triples (b,a,h) with b>=0, h>0, 1<=a<=h and gcd(a,h)=1.
Use triple number 1+v₂(j) at stage j>=1. Each triple receives a divergent
sum of 1/j. Act only if b is already selected through the previous cutoff.
Every eventually selected b qualifies from some stage onward. Tasks for
b=0 can always be served by a block of zero residues containing at least
one unit of reciprocal-prime mass in its progression.

### Bounded extension

Let E₀ be the primes through Z with nonzero residue. Put
A(E)=product over q in E of (1-1/q)^(-1), the full harmonic weight of
E-smooth integers. The continuation with zero residues after Z selects
only E₀-smooth positive offsets. First extend by zeros to L so large
that the E₀-smooth tail after L is below epsilon/4. The final W(E₀)
is at most the zero continuation's weight plus epsilon/4, by stability.

Fix rational 0<c<=1/8 with 12 A(E₀)c²<epsilon/4 and put t_j=c/j.
At each stage let E be the accumulated nonzero support and A=A(E).
Choose M with the full E-smooth harmonic tail above M less than
epsilon*2^(-j)/(8t_j). All finite smooth-tail decisions follow by
subtracting a finite sum from the rational Euler product.

Include a fresh prime f with residue 1 to guarantee a new selected
offset even when the task is skipped. Take d=f if r(2)=0 and d=2f
otherwise. For each old odd prime q choose a nonzero class of f
avoiding d=r(q) mod q, possible since q>=3. CRT and prime progression
divergence allow arbitrarily large f in these classes. Assign zero to
the other new primes through d. Then d avoids every class through d,
including f, so is forced. Count f in Q.

For a qualifying positive b choose distinct primes q_m for 1<=m<=M
above d,M,b,h and give them residue b. Include them in Q. Choose f and
the q_m large enough in advance that eta=w(Q) is at most both
2^(-j)/32 and epsilon*2^(-j)/(64A). Choose P above all these primes,
in the task progression and with p=b/m mod q_m for every m. These
conditions give a reduced progression by CRT. Take primes until
t_j/2<=delta=w(P)<=t_j, starting with 1/p<=t_j/2. Assign residue b
to P. Then q_m divides pm-b and blocks pm at b whenever it enters
the scan, including at future stages. For skipped or zero tasks take
P empty and Q={f}. Finish the interval, filling unused primes by zeros.

The new Euler product A' is at most A/(1-eta-delta), by the ordered
geometric series. Hence A'<=2A and A'-A<=2A(eta+delta). The cost of
a stage in the finite telescope is bounded by

    eta A' + delta (epsilon*2^(-j)/(8t_j) + A'-A)
      <= 3A eta + epsilon*2^(-j)/8 + 2A delta².

Before stage j, A<=2 A(E₀) j^(2c), by -log(1-x)<=2x in this range.
The quadratic terms sum to at most 12 A(E₀)c² using sum j^(-7/4)<3.
The total including the initial tail is less than epsilon. Each positive
owner gets divergent P mass in every requested progression. If a
two-sided approximation to the zero continuation is desired, the shared
prefix through L already gives the lower bound within epsilon/4.

### Divergent extension with the same ownership requirements

Serve each qualifying task by a whole interval assigned to its owner
with progression mass at least one. After each stage force an additional
unit of rough weight as follows. Write Z' for the current cutoff. Use
c=1 if r(2)=0 and c=2 otherwise. Choose one reduced progression for
candidate primes p>Z' so that cp avoids r(q) for each old prime q,
as for f above. For c=2 impose in addition 2p=1 modulo a fresh odd
prime l>Z', give l residue zero and start p above l+1. Thus 2p-1
is composite and no prime greater than p can divide it.

Scan candidate primes in order, keeping p iff no earlier kept q divides
cp-1. The kept set has divergent reciprocal sum, as proved below.
Stop once the sum reaches c. Assign residue 1 to kept primes and zero
to all other new primes through c times the last kept prime. No later
kept q can hit cp-1, by the extra congruence for c=2 and by size for
c=1. Hence every cp is forced. These disjoint intervals add at least
one each. All new first residues are selected.

### Why the independent prime list cannot run out

Suppose the kept primes have finite harmonic mass B. For fixed Y larger
than the prime factors of the candidate progression modulus h', retain
candidate primes avoiding cp=1 mod q for every kept q<=Y. They have
harmonic mass through X at least

    exp(-3B) log log X / phi(h') - O_Y(1).

Each restriction deletes one of q-1 reduced classes at a fresh odd
prime and log(1-1/(q-1))>=-3/q. Apply fixed-modulus [Mertens in
progressions](https://doi.org/10.1016/0022-314X(74)90032-8) after CRT.
All remaining rejected primes p have an earlier kept q>Y with q|cp-1.
For fixed q the harmonic cost of p>q in this class through X is at most
C(1+log log X)/q uniformly. Indeed on [2^j q,2^(j+1)q) apply the
elementary upper sieve to the consecutive progression indices, skipping
only the modulus prime q. This gives O(2^j/(j+1)) primes. The full
square-weight proof is in the [pinned #216 note](https://github.com/Svyable/erdos-460/blob/4c37ea178559c5b07ec3e3da2c572221f86543b4/research/affine-defect/README.md).
Choose Y so the tail times C is less than half the displayed coefficient,
then let X grow. The kept primes must have divergent harmonic mass,
a contradiction. Only the termination proof uses this argument.

## Verification and limitations

Base 845af1dce4134112504e8f0458cb1a33a0131ea5. Run
`bash research/owner-profiles/replay.sh`. Three new modules, 23 named
audits, standalone Lean 4.36.0 and leanchecker. Python covers all 3,224
profiles for D=2 through 11, 146 independent sets, two positive owners
besides 1 in a two-stage example and negative controls. The infinite
schedules, classical inputs, CRT existence and limiting estimates are
on paper. No bound on D<a<n follows from the finite telescope at D.
