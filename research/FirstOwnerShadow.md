# First-owner congruence shadows and the first prime band — Erdős #460

**Status (2026-12-12):** `research/FirstOwnerShadow.lean` is a standalone core Lean 4.36.0 proof of the first-owner shadow, an infinite residue-class exclusion, and exact finite falsifiers. The stronger prime-band theorem in the final section is a **written mathematical proof**, not yet Lean-certified. None of this proves pointwise divergence of the full reciprocal sum or a bounded full-sum subsequence.

## Exact anchored specification

Fix `n ≥ 2`. Select offset 0 and inspect offsets `a = 1, ..., n-1` increasingly. Include `a` iff `gcd(n-a, n-b)=1` for every previously included `b`. The Lean predicate `AnchoredHistory n A` states: 0 is present, all selected offsets are less than `n`, distinct selected offsets have coprime translates, and every candidate compatible with all earlier selected offsets is included. Unlike a free blocker graph, its greedy closure refers to the actual earlier selected offsets. The new recursive executable `scan n n`, identified definitionally with `greedyOffsets n`, satisfies `AnchoredHistory n (greedyOffsets n)` for **every `n>0`** by the proved `scan_invariant` induction and `greedyOffsets_history` theorem. Thus the entire later-owner analysis applies to the actual algorithm without an unproved semantic transfer.

## Certified first-owner sieve

Since `gcd(n-1,n)=1`, offset 1 is always included. For `1 ≤ a ≤ n` the Euclidean identity

```
gcd(n-a,n-1) = gcd(n-1,a-1)
```

is proved in `firstOwnerGcd` using `n-1=(n-a)+(a-1)`. Thus, for every `1<a<n`,

```
gcd(n-1,a-1) > 1  ==>  a is excluded.
```

This is `ownerShadow`. The more general `residueShadow` proves that **any integer `p>1` dividing both `n-1` and `a-1` excludes `a`**. Primality of `p` is unnecessary.

The corollary `elevenRejectedOnProgression` is an unconditional *infinite family*: every anchored history at every `n=5k+1` with `k≥3` excludes offset 11, because 5 divides both `n-1` and 10. Crucially, `elevenRejectedExecutable` now proves the exact same exclusion for the canonical executable `greedyOffsets (5*k+1)`, with *no* history hypothesis. No probabilistic, CRT, sieve or asymptotic lemma is imported.

## Falsifiers and hard boundaries (Lean `decide`)

- **A genuinely selected non-forced prime:** `n=12, a=7` is selected although `n-a=5` has prime divisor 5 at most `a`. The forced-rough minorant misses this actual greedy selection.
- **First-owner rejection:** `n=36, a=11` is rejected even though 11 is prime. Here `gcd(25,35)=5`; the first positive selected offset (1) blocks 11.
- **The converse to the two initial shadows is false:** at `n=11, a=8`, both `gcd(11,8)=1` and `gcd(10,7)=1`, but offset 2 was selected and blocks 8: `gcd(n-8,n-2)=gcd(3,9)=3`. The file certifies the complete greedy scan for these small instances.

These examples distinguish compatibility, guaranteed roughness, and actual chronological acquisition. They show why a prime-support bound for the anchor and first owner alone cannot solve #460.

## A stronger first-band theorem (WRITTEN, not Lean)

Let `z≥3` and `n>2z`. Suppose **every prime at most `z` divides `n`**, and **every prime factor of `n` is at most `z`** (for example, a sufficiently large power of the primorial through `z`). Then **every prime offset `a` with `z<a≤2z` is accepted by the anchored greedy scan**.

Proof: If `2≤b≤z`, some prime `p≤b≤z` divides `b` and `n`. Hence `p` divides `n-b` and `n` and the anchor rejects `b`. So every earlier accepted `b≤z` belongs to `{0,1}`.

Suppose a prime `q` divides `n-a`. If `q≤z`, then `q|n` and so `q|a`, impossible because `a` is prime and `a>z`. Thus `q>z`. If an earlier selected `b>z` shared `q`, then `q|(a-b)` but `0<a-b<z<q`, impossible. If `b=0`, the assumption that every prime divisor of `n` is at most `z` again excludes `q`. If `b=1`, then `q|(a-1)`. Since `a` is an odd prime, `a-1` is a positive even integer and `a-1<2z<2q`. This forces `a-1=q`, impossible because `q` is odd. Consequently no previously selected offset conflicts with `a`, and the greedy rule includes `a`.

The range **cannot simply be extended to `3z`** under these hypotheses: `z=4, n=36, a=11` satisfies the endpoint hypotheses and lies in `(2z,3z]`, but is rejected. The exact mechanism is a new owner at offset 1, not a failure of anchor roughness.

## Formalization gate and remaining apex

Lean run on the exact local source using `leanprover/lean4:v4.36.0`:

```sh
lean -DwarningAsError=true research/FirstOwnerShadow.lean
```

Exit 0; no `sorry`, `admit`, `native_decide`, or custom axioms. Fourteen `#print axioms` checks use only `propext`, `Classical.choice`, and `Quot.sound` or subsets thereof. The exact Lean-checked source SHA-256 is `cff0ff95bf59fac024faca7da39809bd78ed181a459a191c65ddf5c40b37e173`. The source imports only `Init`, and does not touch `Challenge`, `Comparator`, or external analytic dependencies.

**Exact next Lean bridge:** formalize the written first-band theorem using prime divisibility (the executable-scan/historical-semantic bridge is **now discharged**, not inferred from finite `decide` checks). **Exact asymptotic wall:** control all later owners jointly and uniformly at the *same endpoint*. A one-owner congruence shadow, even one excluding whole residue classes, gives neither divergence nor a bounded-full-sum construction.
