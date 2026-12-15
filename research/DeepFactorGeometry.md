# Erdős #460: a cubic-root semiprime belt

**Status:** [Lean-certified] finite arithmetic geometry; [computational]
positive/falsifier/boundary replay; [written] analytic decomposition only.
**NOT** a pointwise solution, bounded subsequence, or analytic sieve proof.
Repository context: Svyable/unsolved-math-lab AGENTS.md and its #460 notes.
Parent: Svyable/erdos-460, [PR #95](https://github.com/Svyable/erdos-460/pull/95)
(upper deep-rough split, analytic upper sieve still written-only).

## Exact spec; conventions stay separate

For any `n>=2`, offsets are **strict** `0<a<n` and carry weight `1/a`.
The anchored scan starts from mark `n` (offset zero), the unanchored scan
does not. Both subsequently inspect `a=1,...,n-1` in order and accept
`n-a` precisely if coprime to every previously accepted mark. They are
*distinct schedules at the same n*. No silent `n`-shift, no `a=n`.
The target is pointwise divergence of the complete anchored sum
`W(n)=sum_{a selected,0<a<n} 1/a` over **every n -> infinity**, or an
explicit unbounded sequence with `W(n)` bounded. Primorial-only bounds
cannot decide this. The unanchored scan is kept distinct in replay.

For `F>=1`, `Deep(n,F,a)` means every nonunit divisor of `n-a` exceeds
`F*a`, i.e. `P^-(n-a)>F*a` with `P^-(1)=infinity`. The inequality is
strict, including at equality of a prime factor and `F*a`.

## Certified geometry: pyramid -> bridge

`research/DeepFactorGeometry.lean` (Lean 4.36.0, Init-only) proves:

1. **Factor-height bound:** for every *actual* factorization
   `n-a=p_1*...*p_k` into nonunits, allowing repeated factors,
   `(F*a+1)^k<=n-a<n`.
2. **Square-root top:** if `n<=(F*a+1)^2`, a deep translate is unit
   or prime. A composite deep translate is impossible there.
3. **Cubic-root belt (NEW):** if `n<=(F*a+1)^3`, a deep translate is
   unit, prime, or the product of **two actual primes**, including
   squares `p*p`. The proof constructs nontrivial factorizations by
   contradiction from the exact divisor-based prime definition; any
   additional prime factor would break the certified height bound.
4. **One-integer CRT fingerprint:** if `p>1 | n-a`, then `n%p=a`.
   For all `0<=b<a`, `gcd(n-b,n-a)=1`: deep marks are forced for
   either scan without changing conventions.
5. **Actual semiprime pair row:** every deep composite above the cube
   threshold has a witness `(p,q)` with both prime, `p<=q`,
   `n-a=pq`, and `Fa<p,q`. Its offset is uniquely determined by its
   pair. If `F>=1`, both `n%p` and `n%q` equal `a`.
6. **Same-integer prime-factor matching:** candidate semiprime rows for
   distinct offsets `a<b` at the same n cannot share *any* factor.
   Otherwise the shared factor would divide `b-a` while exceeding b.
   This also applies to repeated factors inside a single row.
7. **Exact weighted tariff over finite lists of actual rows:** in Rat,

       F * sum_rows(1/p + 1/q) <= 2 * sum_rows(1/a).

   The proof clears positive denominators and handles every row; no
   prime-distribution estimate is asserted. If `F>0` and owner cost
   stays bounded by C, the **prime-factor reciprocal mass** on these
   rows is at most `2C/F`. This is a necessary condition for a
   bounded-cost subsequence, not a contradiction: the required uniform
   lower bound on that prime mass is not proved and may be false.

For `F=floor(log n)` the square-root cutoff is around
`a=sqrt(n)/log n`, and the cubic-root cutoff around
`a=n^(1/3)/log n`. Thus the surviving upper band decomposes into:

- multiple-factor-capable offsets below the cubic-root threshold;
- an actual prime-factor matching of semiprime rows between cubic and square thresholds;
- prime-only deep offsets above the square threshold.

**Counterexample (certified/computational):** `n=9,F=1,a=1` has deep
`n-a=8=2^3`, so removing the cubic threshold would be **false**.
At `n=50,F=2,a=1` the deep translate `49=7^2` likewise falsifies
unrestricted prime-only. Checker also tests exact cube/square equality,
prime-factor cutoff equality, unit `n-a=1`, repeated primes, and
strict endpoints.

## Analytic obligations and exact residual

[Written; not kernel-certified] In the prime-only deep top interval
`a<=sqrt(n-1)` with `n<=(F*a+1)^2`, a uniform short-interval
Brun--Titchmarsh estimate gives a reciprocal bound
`O((1+log F)/log n)` for `1<=F<=n^(1/6)`; it is `o(1)` when
`F=floor(log n)`. The new cubic-root and tariff theorems do **not** give an
unconditional lower bound on the matched semiprime prime-factor mass,
nor an upper bound on the semiprime owner reciprocal cost.
Brun--Titchmarsh is a standard external theorem; see analytic discussion
in PR #95, `research/UpperBand.md` and `research/Escape.md`.

[Written, conditional on PR #95's analytic estimate] At any *same n*
and for each convention separately, a strict middle sum `Y<a<=D`
with `Y<L<=D+1` splits as

    W((Y,D]) = W((Y,L)) + DeepWeight([L,D]) + FringeWeight([L,D]).

The upper-band fringe estimate of PR #95 remains **written only**.
Splitting the deep weight further by the certified cube/square
thresholds does not prove its sum diverges, or construct a bounded
subsequence. Do not transfer the PR #95 analytic status to this clone.

**One residual flip clause:** establish a uniform positive-growth bound
for the same-n **lower** `Y<a<L` and surviving **deep upper** mass
(including the initial prefix for arbitrary nonprimorial n), or exhibit
an explicit unbounded sequence with bounded **complete** strict
anchored greedy cost. Neither is proved in this branch.

## Reproducible replay

    ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean \
      -DwarningAsError=true research/DeepFactorGeometry.lean
    python3 research/check_deep_factor_geometry.py
    python3 -O research/check_deep_factor_geometry.py

The Lean file prints axioms for each of its twenty-two theorems: all
contained in `{propext, Classical.choice, Quot.sound}`, zero sorry.
The exact-Fraction checker separately runs both greedy conventions,
verifies every-earlier-mark coprimality, multiplicity, three-way root
classification, pair-row prime disjointness, exact rational tariffs,
and same-sequence finite splits at the same n.
CI in `.github/workflows/deep-factor-geometry.yml` pins the PR head
and audits the exact theorem list; keep the PR in draft while the
pointwise flip remains open.
