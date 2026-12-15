# Erdős #460 — clean-room exact prime-window classification

**Result: PROOF (finite, unconditional).** This is **not** a proof of
pointwise reciprocal divergence, and not a bounded-sequence construction.
The proof was derived from the strict anchored rule before comparing with
existing drafts. Formal source pinned at `Svyable/erdos-460` main
`f1f50e81bb4cd59aa74103974ea60395b4770859`.

## 1. Exact model and theorem

For each integer `n>=2`, select offset `0`. For `a=1,...,n-1`, select
`a` precisely when `gcd(n-a,n-b)=1` for every earlier selected `b`.
The selected positive offsets are charged `1/a`; `a=n` is excluded.
The Lean `Run n a` is this precise recursive anchored rule; its theorem
`run_schedule` verifies that each nonselected offset has a genuine
previously selected prime-divisor witness.

Let `Y>=2`, and assume **every prime p<=Y divides n**. For every prime
`q` satisfying `Y<q<=3Y` and `q<n`, the exact equivalence is

    q is selected
      IFF q does not divide n AND
          there is no prime p>Y with p|(n-1) and q=2p+1.

This is `canonical_prime_window_iff`, proved in pure Lean 4.36.0 with
`import Init` only. In particular, EVERY prime `q` in
`(Y,2Y+1]` with `q∤n` is selected (`first_prime_window_forced`).
The exceptional `p,2p+1` are *both prime*, but there is no claim
that infinitely many such pairs exist. The theorem is valid for all
`n`, not just primorials, satisfying its explicit prime-prefix input.

### Proof (exact, independent of greedy-history relaxation)

For any selected `b>=2`, the anchor forbids a prime factor of `b`
that also divides `n`. Since all primes `<=Y` divide `n`, every
selected `b>=2` must have `b>Y`. Because `2|n`, every selected
positive `b` is odd. Similarly each prime `q>Y` is odd.

Suppose `q∤n` is rejected. Its **actual greedy history** supplies an
earlier selected `b<q` and a prime factor `p` of both `n-q` and
`n-b`. If `p<=Y` then `p|n` and `p|(n-q)`, so `p|q`; since q is
prime this implies p=q, contrary to p<=Y<q. Thus **p>Y** and odd.
The anchor `b=0` cannot be the owner, since `q∤n`.

If `b>=2`, then b is odd and b>Y. The positive gap `q-b` is even
and strictly less than `2Y`. But it is divisible by odd `p>Y`;
a positive even multiple of such p is at least `2p>2Y`, a
contradiction. Consequently **b=1 is the sole possible owner**.
Now `q-1` is even, below `3Y`, and divisible by odd p>Y. It must
be exactly `2p`, so `q=2p+1`. Because `b=1` owns p, `p|(n-1)`.

Conversely, if prime p>Y divides `n-1` and `q=2p+1`, then p divides
both `n-q` and `n-1`, and the genuinely selected offset 1 rejects
q. If `q|n`, the anchor rejects it. Those are the **only** possible
reasons for rejection. This proves the equivalence in both directions.

The proof eliminates ALL positive selected owners `b>=2` from this
window; it does not merely bound owner spacing or products of labels.

## 2. Fixed-prefix CRT sanity check

For a fixed `D<n`, the anchored selection through offset D depends
only on the residues `n mod p` for primes `p<=D` — equivalently
`n mod P(D)`, where `P(D)=prod_{p<=D}p`. Indeed, any shared prime
factor of `n-a` and `n-b`, `0<=b<a<=D`, divides `a-b<=D`; all
such collisions are therefore decided by residues modulo these
primes. An induction on the actual scan establishes identical
prefixes whenever two endpoints greater than D have the same
residues. The checker confirms 500 such comparisons. This finite
periodicity does **not** give a bounded full reciprocal sum: CRT
moduli grow and the selected tail after D remains unrestricted.

## 3. Falsification, exact scope, and boundary

**Sharp failure beyond 3Y (genuine scan, Lean-certified):** for
`Y=10`, `n=2520` is divisible by every prime <=10.
`b=11` is selected, and `q=37` is prime, does not divide 2520,
and lies in `(3Y,4Y]`. It has no owner-1 exception
(`(q-1)/2=18` is composite and does not divide 2519).
Nevertheless `13` divides both `2520-11=2509` and
`2520-37=2483`. Therefore the *actual selected* owner 11 rejects
37. `fourY_extension_falsifier` proves this directly in Lean.
An independent exhaustive checker found this as the first witness
among all `n<=2520` and eligible Y (then necessarily Y<=12).
No assertion is made about unrestricted minimality at larger n.

**Owner-one reuse inside the certified window (genuine scan,
Lean-certified):** take `Y=20`, `P(Y)=9699690`, and

    n = 595*P(Y) = 5771315550,
    n mod 23 = n mod 29 = 1.

In the strict anchored prefix to offset 60, the selected offsets are
`0,1,23,29,31,37,41,43,53`. Offset 1 owns both prime factors
`23,29` of `n-1`. It rejects **two distinct prime offsets**
`47=1+2*23` and `59=1+2*29` with genuine common divisors.
The Lean theorem `crt_two_prime_offsets_rejected` certifies both
rejections for the recursively defined schedule. This falsifies any
attempt to infer “at most one rejected prime per early owner” from
the clean-room classification. The prefix reciprocal sum
`1.203760093...` is a **truncated** value, NOT an upper bound on
S(n) or evidence of a bounded subsequence.

## 4. Comparison after the first pass — drafts #111 and #122

- PR #111 at `4f3bfa490424ed1583428e233284e1d6a54e70de`
  studies quarter-rough rejections, owner b and factor p via
  `a=b+2p`, for the higher band above 3Y, with a cubic-band
  uniqueness claim. It does not assert the all-prime-offset
  **if-and-only-if classification in (Y,3Y]**.
- PR #122 at `5b675c136e17baf956dd2b83e941c60b3bca85b7`
  certifies owner-wheel spacing and cofactor restrictions above 3Y;
  its 19-primorial owner 31 blocks offsets 89 and 149. The present
  prime-window theorem uses the same underlying difference parity,
  but rules out *every* b>=2 owner on the lower window and gives
  exactly the surviving owner-1 Sophie-Germain condition, regardless
  of any quarter-rough threshold or cubic cutoff. The CRT witness
  shows the surviving owner 1 can still block multiple offsets.

This is **complementary finite rigidity**, not a claim of greater
asymptotic leverage than the quarter-rough wheel or novelty priority.

## 5. Exact missing implication

The theorem only controls a first window of size O(Y). Even for
`n=P(Y)`, where every prime q>Y fails to divide n, its forced
prime-reciprocal mass on `(Y,2Y]` is of order `1/log Y` by the
standard prime harmonic estimate — it tends to **zero**, not
infinity. This observation is **written analytic background only**,
not used by or formally proved in Lean.

To resolve Erdős #460 positively one still needs an all-n **multiscale,
same-endpoint** lower bound for the complete selected cost, controlling
prime rejections by owners beyond 3Y (including odd n and endpoints
without a large prime-loaded prefix). Alternatively, refutation needs
an explicit increasing sequence with bounded **complete** anchored
cost, including its full reciprocal tail after every prescribed CRT
prefix. Neither implication is provided by this theorem.

## 6. Verification

    lean -DwarningAsError=true research/CleanRoomPrimeWindow.lean
    python3 research/check_cleanroom_prime_window.py
    python3 -O research/check_cleanroom_prime_window.py

The Lean proof uses no sorry/admit/custom axioms; all `#print axioms`
are in `{propext, Classical.choice, Quot.sound}`. The checker uses
only exact integer gcd/divisibility and exact rational prefix
arithmetic, and checks both positive and falsifying genuine histories.

## 7. NEW: two-stage arithmetic closure through `5Y` (2026-12-12)

**Status: Lean-certified finite theorem and exact rational transfer, not a
pointwise divergence proof or a bounded-subsequence construction.** This
extends the earlier 3Y theorem; the extension was checked against the
post-first-pass PR #111/#122, the later quarter-rough residue-cut PR #142,
and current related owner-cut drafts. Those projects do not supply this
specific *history-free arithmetic iff for all prime offsets through 5Y*.
No global novelty or priority claim is made.

### The missing bridge closed

Define a first-window arithmetic certificate, containing NO greedy-run
predicate,

    E(b): b is prime, Y<b<3Y, b<n, b∤n,
          and there is no prime r>Y with r|(n-1), b=2r+1.

Define two forms of genuine prime-divisor hits:

    O(q): there is a prime p>Y with p|(n-1),
          and q=2p+1 OR q=4p+1;
    L(q): there are b,p with E(b), p prime, p>Y,
          p|(n-b), and q=b+2p.

Under exactly the original 3Y hypotheses (`Y>=2`, every prime `p<=Y`
divides n), for **every prime q with `Y<q<=5Y` and `q<n`**,

    Run(n,q) IFF q∤n AND NOT O(q) AND NOT L(q).

This is the theorem `five_window_arithmetic_iff`; **all predicates on
the right are determined by the single integer endpoint n**, with no
selection predicate, arbitrary blocker assignment or preliminary
history replay. The earlier 3Y theorem is recovered because
`L(q)` can occur only for `q>3Y`.

### Why exactly two stages suffice

An actual rejected q has an earlier selected owner b and a shared
prime factor p. Since q is prime, q∤n, and all small primes divide
n, the shared p exceeds Y. Parity makes both q and every positive
selected b odd. For owner 1, the even difference q−1 is below 5Y,
so its only possible positive even multiples of p are **2p and 4p**.
The fourfold possibility was missing from the initial 3Y rule.

For selected b>=2, primorial-prefix exclusion forces b>Y. Thus
`0<q-b<4Y`, and the only possible even multiple of p>Y is
`q-b=2p`, forcing b<3Y. Every selected b in `(Y,3Y)` is prime:
if composite, it has two nonunit factors both >Y, hence
`b>=(Y+1)^2>3Y`. The existing 3Y theorem now decides its selected
status using E(b). Conversely, every O(q) or L(q) is an *actual*
selected earlier owner and a genuine shared divisor at this same n.
No extra sieve/analytic assumption occurs.

### Exact weighted bridge to the ORIGINAL strict full sum

With `strictOffsets n = [1,...,n-1]`, `fivePrimeOffsets n Y` the
arithmetic list of primes satisfying `Y<q<=5Y` and `q<n`, and
`weightedOffsets P xs` the exact rational reciprocal sum selected by
predicate P, Lean proves:

    weightedOffsets (ArithmeticFive n Y) (fivePrimeOffsets n Y)
       = weightedOffsets (Run n) (fivePrimeOffsets n Y)
       <= weightedOffsets (Run n) (strictOffsets n).

`five_window_weight_exact` proves equality (by the finite arithmetic
iff). `five_window_le_full_cost` proves the strict full-sum lower
bound via a kernel-checked nonnegative filter inequality. It does NOT
prove the left side grows uniformly: this is a finite window of
constant multiplicative width, and its guaranteed prime harmonic
weight can shrink with Y. No tail beyond 5Y is bounded.

### Genuine sharpness and independent checks

- **Later owner enters beyond 3Y:** n=2520, Y=10; b=11 selected,
  p=13 divides n−11 and n−37, rejecting prime q=37. The 3Y
  owner-one-only rule is false for q=37, while L(37) is true.
- **Fourfold owner-one hit:** n=6930=3*P(11), Y=11, p=13 divides
  n−1=6929, and prime q=53=4*13+1 is rejected. No 2p+1 owner-one
  witness exists for q=53. `fourfold_owner_one_rejected` is a Lean
  theorem, and `prime_53` certifies primality under the pinned
  divisor-based predicate.
- The independent genuine-history checker verifies the arithmetic
  iff on **1,832 actual endpoints** including all eligible prime
  offsets through 5Y, and first-window certificate/owner correctness.
  The new checks use explicit failure exceptions so Python `-O` does
  not erase them. Exact Fractions check the window/full-sum bridge
  at n=210, 2520, 6930. No probabilistic estimate is inferred.

### Remaining bridge, explicitly open

The 5Y closure is finite. An unconditional proof of Erdős #460 still
requires a **uniform multiscale same-n weighted lower bound**, including
histories without a large primorial-loaded prefix and owner reuse far
past the first two windows; or an explicit unbounded sequence of n
with the COMPLETE strict anchored reciprocal cost bounded. PR #95's
sieve and related owner-cut estimates are not acquired as theorem
status from this finite proof. Clone the plan, never its proof status.
