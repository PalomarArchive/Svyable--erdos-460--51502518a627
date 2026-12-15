# Exact signed-wheel tail classification (Erdős 460)

Pinned main 4adf6820ddf3083584cd6299e9d1063e7a0556b9, inherited AcquisitionFixedPoint.lean blob
8f72fe48981c6466fd41659726ad9fea33f56ea1. The predicate Greedy
includes the anchor 0, and the positive reciprocal sum excludes 0
and n. Wheel(M,Y) means every prime <=Y divides M; assume Y<M.
The wheel may be a primorial multiple, not necessarily the exact
primorial. No assumption of independence or analytic distribution.

**New certified finite classification** (ShiftTail.lean, Lean
4.36.0, warnings as errors, exit 0):

* n=M, 1<=d<=Y: selected iff d=1.
* n=M+1, 1<=d<=Y and Y>=2: selected iff d=1 or d=2.
* n=M+s, s>=2, 2s<d<=Y: selected iff d-s is prime.
* n=M-s, s>=1, d>0 and s²<s+d<=Y: selected iff s+d is prime.

The positive shift s itself is rejected by the anchor. At offset
s+p with p>s, p prime and s+p<=Y, every potential shared prime
must divide both M and M-p, so must equal p. The only previous
possible hit is s, which is rejected. Even for p<=s, the isolated
mark at s+p forces acquisition of p no later than that offset.
Consequently every composite d-s in the classified tail is
rejected by an earlier p-owner. For negative shifts p>s gives
the forced offset p-s before its own modulus. For each p<=s,
there is a power p^k in (s,ps] subset (s,s²]; the isolated
mark M-p^k forces acquisition before the end of that transient.
This eliminates all composite shifted offsets in the stated tail.

All positive shifted primes in the classified tail are proper;
indeed *every* d>=s+2 through Y has a prime divisor of its mark
at most d. Thus the whole rough tail of that prefix is empty.
The negative shifted prime offsets are rough. These are
local prefix statements, not statements about the entire rough
sum or the distribution of arbitrary n.

**Analytic consequence certified on local Mathlib 4.35.0-rc2**
(ShiftTailWeight.lean, warnings as errors, exit 0):
Let P(s,Y)=sum_{s<p<=Y} 1/p, p prime, and H(S,D) be the
positive selected reciprocal sum up to D. The uniform inequalities
are

    P(s,Y-s)/2 <= H(S,Y)       (positive shift s>=2)
    P(s,Y)   <= H(S,Y-s)      (negative shift s>=1).

The prime harmonic divergence theorem in Mathlib supplies
divergence of P(s,Y) for fixed s; monotonicity gives the uniform
bounded-shift statements. In particular for every B,C, for
all sufficiently large Y and ALL M>Y with Wheel(M,Y),
ALL anchored greedy scans at M+s (2<=s<=B) or M-s (1<=s<=B)
have full strict reciprocal weight at least C. The exceptional
prefix weights are exactly 1 and 3/2 at M and M+1.
No claim is made that their full weights are bounded.
The reciprocal weight here is a real Finset sum over the exact
merged Acquisition.Greedy offset predicate; no rough/proper
labels are transported by a convention shift. The rational-cast
and root Finset adapters are not separately added here.

A useful written quantitative corollary of the finite lower
inequalities and classical prime Mertens asymptotics: for each
fixed C choose delta in (0,1) with (1/2)log(1/delta)>C.
Then, eventually in Y, even shifts with 2<=s<=Y^delta or
1<=s<=Y^delta on the negative side cannot give full weight
<=C. Indeed the tail between Y^delta and Y-Y^delta tends
to log(1/delta). This asymptotic corollary is written only;
the finite inequality and bounded-shift divergence are certified
as specified above.

**Scope and remaining exact gate.** This rules out a family of
candidate bounded subsequences, not all possible endpoints or
all profinite profiles. It does not rule out M and M+1, growing
residues beyond the controlled range, or endpoints not close
to a wheel multiple. For the zero/unit-shift families all
potential divergence is after the wheel cutoff. To settle the
full all-input conjecture one still must prove the merged
Acquisition.GreedyDivergence target or construct its negation;
a lower bound on the exact primorial middle alone is insufficient
for the universal positive direction. No novelty, resolution,
Palomar submission, or merge claimed.

**QA:** core Lean 4.36.0 passed 15 named audits; the same core
and merged dependency replayed on 4.35.0-rc2, and the real
weight proof passed 12 named audits there. All audited
dependencies are within propext, Classical.choice, Quot.sound.
No admissions. Local Mathlib 4.36.0 was unavailable; exact-head
CI on the repository's pinned Mathlib 4.36.0 is mandatory.
Independent direct gcd replay with exact Fractions: normal and
optimized Python passed 7812 prefixes, 110220 positive-tail
bits, 62855 negative-tail bits, 662 zero/unit controls,
128964 empty-rough-tail checks. These are finite sanity checks,
not the proof. No full Lake build claimed.

Reproduce the core in a temporary directory containing the
merged AcquisitionFixedPoint.lean and ShiftTail.lean:
    lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
    LEAN_PATH=. lean -DwarningAsError=true -o ShiftTail.olean ShiftTail.lean
For the weight proof use the repository Mathlib environment,
prepend this temporary directory to LEAN_PATH and run
    lean -DwarningAsError=true ShiftTailWeight.lean
CI performs the exact-source replay and named transitive-axiom audit.
