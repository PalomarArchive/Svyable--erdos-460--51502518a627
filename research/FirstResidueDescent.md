# Erdős #460 — first-residue / quotient-descent certificate

**Status:** PURE, exact finite theorem in Lean 4.36.0, no `sorry`,
`admit`, or custom axioms. **Not an asymptotic resolution.**

Base: `Svyable/erdos-460` main
`845af1dce4134112504e8f0458cb1a33a0131ea5` (2026-12-12).
The trusted source is `research/AcquisitionFixedPoint.lean`, whose
`Ledger` is proved equivalent to the true strict anchored greedy rule,
not a relaxed prime assignment. The sentinel `tau p = n` denotes an
unclaimed prime; `prime_deadline` rules it out when `p<n`.

## Exact unconditional equivalence (PURE)

For **each fixed n**, `p<n` prime, and **the genuine ledger** `tau`,
write `r = n % p`, `k = n / p`. Then

    p < tau p  <->  exists q prime,
       q < p  and  q | k  and  tau q < r.

The order of the last two tests matters: a small factor of `k`
is NOT sufficient; it must have been acquired **before the first
p-hit r**, potentially at the zero anchor. Equivalently,

    tau p <= p  <->  for all primes q < p dividing k,
                             r <= tau q.

In particular, if `k` has no prime factor below `p`, then
`tau p <= p` (`early_of_cofactor_rough`).

This statement is about *late acquisition of p*, not the number of
offsets rejected by p, the size of the reciprocal sum, or the rough
part of the original problem.

### Proof mechanism

If `tau p > p`, then the first residue `r<n` is a p-hit and has
not selected p; the exact coverage/synchrony rules yield an earlier
owner `c=tau q<r` of a prime `q != p` dividing `n-r`.
The gap `r-c` is a positive multiple of q, hence
`q <= r-c < r < p`. As `n-r = p * floor(n/p)` and
`q,p` are distinct primes, `q | floor(n/p)`. Moreover, if
`gcd(n,r)=1`, then `c>0`: otherwise the zero anchor would
own `q`, forcing `q | n` and `q | r`.

Conversely, `q | k` and `tau q<r` give `q | n-r` and
make `r` incompatible with the earlier q-owner. A p-owner
with time at most p must equal the unique residue `r` modulo p,
contradicting synchronization. `prime_deadline` supplies the
existence of a finite p-owner. This establishes the biconditional
without probabilistic inputs or independent residue assumptions.

## Falsifiers and boundary cases (COMPUTATIONAL)

- `n=8, p=3`: `tau(3)=5`, `r=2`, `k=2`, witness
  `q=2` has `tau(2)=0`. **Zero-anchor debt exists**, so it
  cannot be charged to positive selected mass.
- `n=13, p=5`: `tau(5)=8`, `r=3`, `k=2`, witness
  `q=2` has `tau(2)=1`, a positive predecessor.
- `n=7, p=3`: `tau(3)=1`, `r=1`, `k=2`.
  Although `2 | k`, `tau(2)=1` is **not before** r.
  This falsifies the tempting timing-free converse.
- `n=29`: both `p=11` (`tau=18`) and `p=13`
  (`tau=16`) have the **same** positive predecessor
  `q=2`, `tau(2)=1`. This falsifies injective charging of
  late primes to earlier owners.
- `n=6`: primes 2 and 3 are owned at anchor zero, a boundary
  where `n % p = 0` and no late-debt witness exists.

The replay program independently computes the GCD-greedy sequence
and owner timestamps from factorization, then checks the iff for
**17,313 (n,p) cases over 2 <= n <= 400**, including the stronger
positive-owner claim and explicit falsifier controls.

## Verification commands

    # From the repository root. The import must be built first:
    lean -DwarningAsError=true -o research/AcquisitionFixedPoint.olean research/AcquisitionFixedPoint.lean
    LEAN_PATH=research lean -DwarningAsError=true research/FirstResidueDescent.lean
    python3 research/check_first_residue_descent.py
    python3 -O research/check_first_residue_descent.py

The six `#print axioms` declarations in the Lean module each
report only `[propext, Quot.sound]` on the pinned toolchain.

## Exact remaining obstruction (OPEN)

The equivalence is an arithmetic **bridge**, not a mass inequality.
A positive pointwise solution to #460 would require a bound on the
**same endpoint n** preventing all relevant prime first hits from
being prepaid by cheap zero/earlier owners while preserving enough
reciprocal weight in the actually selected offsets. The naive
injection from late primes to predecessor owners is disproved above.
The double incidence

    q prime < p prime < n,
    q | floor(n/p), tau(q) < n % p

is now a precise source-side constraint for such a bound. Proving
a useful uniform *capacity* estimate on this incidence across
logarithmically many p-scales, or explicitly constructing a bounded
greedy reciprocal subsequence through the full tail, remains open.
No averaging over n or primorial-only result supplies that claim.