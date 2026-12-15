# Definition zero: the acquisition fixed point

Base: Svyable/erdos-460 main 11102288b8d9ca653de02710142dd96da0c94c44
(merged offset-transport PR #45). Lean 4.36.0, core-only.
Scope: exact finite model and logical reduction, not a divergence proof.
No existing research branch is modified.

## 1. Source specification

The source strict anchored selection is on offsets 0<=d<n; zero is an
anchor and is not charged. Positive selected marks are n-d. In Finite.lean
the predicate Greedy true n A requires interval membership, pairwise
coprimality, anchor compatibility and greedy maximality in decreasing mark
order. OffsetTransport.lean (now main) provides the separate infinite to
finite bridge. This work uses the strict finite question only and does not
transfer rough/proper labels or assume a primorial restriction.

For n>=2, write S for all selected offsets including zero. Define
Greedy n S by

    S(d) iff d<n and for every a<d with S(a), gcd(n-d,n-a)=1.

The well-founded predicate selected constructs this independently.
Greedy is unique. For n=0 the set is empty; for n=1 it contains zero only.
The standalone TranslatedGreedy is the predicate-membership version of
Finite.Greedy true n A; both coordinate transformations and their round
trips are proved. The actual Mathlib import adapter from Finset membership
and the rational-to-real/Tendsto adapter are not built in this core-only
research module. Do not describe this as a certified import of the entire
upstream analytic statement. The strict rational all-input formulation is
itself proved equivalent to the owner ledger formulation.

## 2. Define the object without the selected set

Use a canonical function tau: Nat -> Nat. tau(p)=n is the sentinel for
unacquired primes; nonprimes always have this sentinel. Bounds require
tau(p)<=n. For primes there are exactly three structural constraints:

* Incidence: if tau(p)<n, then p divides n-tau(p).
* Synchrony: if p owns a finite offset a and prime q divides n-a, then
  tau(q)=a. The entire prime support is acquired together.
* Causal coverage: for every d<n with n-d>1, some prime p dividing n-d
  satisfies tau(p)<=d. Equality is self-coverage, not rejection.

These are the fields of Ledger, plus boundedness and the nonprime
canonicalization. They mention neither S nor the value of the desired
harmonic sum. The prime predicate is elementary (p>1 and divisors are
only 1 and p); existence of prime factors and the coprimality criterion
are proved using core Nat strong recursion.

An offset is Fresh iff d<n and every prime dividing n-d has tau(p)>=d.
The self-consistent Schedule equivalence is

    tau(p)=d iff Fresh(d) and p divides n-d   (p prime, d<n).

Incidence + synchrony + coverage imply this equivalence; conversely the
equivalence implies the ledger. A ledger is not a relaxed covering model:
these constraints determine exactly one tau for every n, with existence
obtained from the independently constructed greedy rule. In particular
one cannot use a low-cost arbitrary cover as a counterexample.

## 3. What is actually charged

The accepted set is exactly the distinct finite values of tau on primes,
plus the unit offset n-1 (for n>0). The anchor is excluded from cost,
and the unit acquires no prime. Therefore for n>=2

    W(n) = 1/(n-1) + sum_{a in distinct tau(p), 0<a<n} 1/a.

The unit cannot be an owner, so there is no double count. Lean certifies
equality of the actual finite support lists, and exact rational cost.
It also certifies equivalence of the full quantifier shapes

    for every natural C there exists N such that for every n>=N,
    every valid ledger tau has cost >= C

and greedy divergence. The negation is exactly existence of an integer
threshold C with arbitrarily large n and a valid ledger of cost < C.
There is no average, limsup, density-one or primorial quantifier hidden
in this definition. Integer thresholds are cofinal in real thresholds.

## 4. Exact invariants and the next proof obligation

The following are certified:
- every prime p<=n has tau(p)<=n-p (its own prime mark is a deadline);
- every prime p>n has tau(p)=n;
- for n>0, tau(p)=0 iff p divides n;
- for each delayed occurrence p|n-d with d<tau(p), some distinct prime q
  divides n-d and has tau(q)<d and q<=d-tau(q).

The last implication retains the actual common endpoint and actual
earlier acquired owner. It is not a claim that all rejected offsets have
unique blocking primes; neither prime masses nor owner costs may be
summed without deduplicating the appropriate fibers.

The exact next invariant to investigate is the cumulative distinct-owner
count C_n(t)=#{a: 0<a<=min(t,n-1), a=tau(p) for some prime p}.
For n>=2, writing D=n-1, discrete summation by parts gives the written
identity

    W(n)=1/D+C_n(D)/D+sum_{t=1}^{D-1} C_n(t)/(t(t+1)).

This is a mathematical identity, not an additional analytic assumption.
It follows by exchanging the finite sums, since for each owner a,
1/D+sum_{t=a}^{D-1}(1/t-1/(t+1))=1/a. It is independently checked
in the regression, but not a separate Lean theorem in this file.
It replaces a reciprocal prime-count objective by the correct distinct
acquisition-event process; the kernel-checked cost-support equality
is the formal foundation.

A genuinely useful next lemma must lower-bound this weighted cumulative
count uniformly over all actual ledgers at unbounded n, or exhibit
unbounded n with bounded count integral. The existing #43 sieve
supplies distinct witness-prime mass, not distinct owner times.
Specifically, use its live qualifying witnesses only after auditing its
written analytic input, and seek a sub-logarithmic loss in the excess
load after grouping by a=tau(p). The ledger's synchrony, incidence and
strict predecessor inequality are the exact structural hypotheses for
that attack. PR #44's covariance model is not an all-input transfer.
The earlier four-q matching proof is finite and does not reach a
growing range; no extra mask experiments are required here.

## 5. Verification and adversarial controls

Replay with the pinned toolchain:

    lean -DwarningAsError=true research/AcquisitionFixedPoint.lean
    python3 -O research/acquisition-fixed-point.py

The final core check exits zero. All printed theorem axiom sets use
only propext, Classical.choice, Quot.sound, with no sorryAx.
The rational evaluation control harmonic [1,3] returns 4/3; it is an
evaluation, not a kernel proof of that numerical identity.
Failed elaboration traces are retained in evidence/attempts.
Independent exact gcd and factor-owner scans agree for n=0..500.
Full enumeration of finite prime-time assignments n=0..12 includes
invalid schedules and confirms uniqueness. Each of the three arithmetic
constraints has a deletion countermodel, so none can simply be removed:
n=3 fake incidence, n=6 unsynchronized owners, n=2 absent coverage.
See replay log for exact tuples. These controls concern the finite model,
not asymptotic evidence. No independent fresh-checkout or Mathlib full
Lake build was performed. No external submission, contact or merge.
