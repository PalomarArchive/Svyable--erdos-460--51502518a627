# Unbounded delayed-prime multiplicity at one actual blocker

**Status:** WRITTEN exact finite-structure theorem + COMPUTATIONAL regression, not Lean-kernel-certified and **not** a proof or counterexample to pointwise Erdős #460. No external search, submission, or priority claim.

## Pinned target and nonduplication

Canonical `Svyable/formal-conjectures` main AGENTS.md blob `0e9ed03d43828254182649b4f99e02c3832305dd`. `Svyable/erdos-460` `Challenge.lean` blob `919ec12a277f34309fce2759a45abf791d7ee6ec`. Branch base main `f1f50e81bb4cd59aa74103974ea60395b4770859`. The full target is divergence of the **whole strict truncated greedy reciprocal weight**, at every sufficiently large endpoint and in both conventions; neither rough-only divergence nor a primorial-only result suffices. No source statement is changed.

Closest inspected live work: #102's finite `q P^r<n` cross-prime factor capacity (with two real target primes at one offset), #97's single-`p` quotient-window distinctness, #99's common-owner product bound, and #105's narrow **distinct-offset** `L`-rough candidate supply. The theorem below is a new *unbounded cross-`p` same-offset adversary*, not a clone of their certified status. Backwards ledger: analytic eligible prime-hit supply (partly written) -> actual delayed-hit/blocker assignment -> **limit cross-prime reuse of one blocker** -> global demand versus weighted positive-owner capacity -> full divergence. This attacks and falsifies the constant-capacity version of the third arrow. The height-sensitive version stays open.

## Theorem — unbounded actual same-offset delayed incidences

For every integer K>=1 there exist odd n>a>=16, with a congruent to 4 modulo 6 and gcd(n,a)=1, and at least K distinct odd primes p in (a/2,a), such that for the **actual anchored greedy scan** at endpoint n:

1. Offset 1 is selected and owns both 2 and 3, since 6 divides n-1.
2. Each p is not anchor-owned and has **exactly one** earlier positive occurrence of a mark divisible by p, namely b=a-p in (1,p). The offset b is odd and not selected: if anchor-eligible, n-b and n-1 share factor 2, so it is rejected. Hence p is unacquired before a.
3. Offset a is anchor-eligible but rejected because 3 divides both n-a and n-1. Every listed p divides n-a, remains unacquired through a, and supplies a distinct delayed candidate incidence (a,p) rejected by the **same actual positive blocker 3, owner offset 1**.
4. In the quotient-candidate notation of #97, n mod p=a-p, so a=(n mod p)+p: this is j=1 for every p. The earlier j=0 occurrence may or may not be anchor-eligible; do **not** call a the first anchor-eligible occurrence.

The same witnesses work in the unanchored convention because 1 is still selected. No bound on whole selected reciprocal weight is obtained.

### Explicit construction

For integers j>=1 put

    a=6*2^j+4,
    S={p prime: a/2<p<a-2},
    Q=product_(p in S) p,
    L=lcm(6,a)=3a.

On any stage with S nonempty, gcd(L,Q)=1: p in S exceeds 3 and cannot divide a, as a/2<p<a. Let t in [0,Q) be the inverse-defined integer satisfying L*t ≡ a-1 (mod Q), and set

    n=1+L*(t+Q).

Then n ≡1 (mod 6a), n ≡a (mod Q), and n>a² because Q>a/2 and L=3a. For each p in S, b=a-p is odd, b>=3 and b<p; the positive offsets <a congruent to n modulo p consist **only** of b, as p<a<2p. Since n odd, n-b and n-1 are even: the already-selected mark at 1 rejects b whenever it is anchor-eligible. Since n≡1 (mod a), gcd(n,a)=1; since n≡a≡1 (mod3), n-a and n-1 share 3, so a is rejected. All p divide n-a. This supplies the exact actual-greedy witness at each finite stage without probabilistic assumptions.

### Unbounded supply, no prime-density theorem

The intervals

    (a_j/2,a_j-2)=(3*2^j+2, 6*2^j+2)

abut: the next interval starts at the preceding right endpoint; these endpoints are even, so all sufficiently large primes lie in exactly one such interval. Were |S_j| bounded by K eventually, the prime reciprocal sum would be bounded by a finite initial part plus K sum_j 1/(3*2^j+2), which converges. This contradicts the elementary divergence of sum_prime 1/p: if that sum converged, the Euler products prod_(p<=X)(1-1/p)^(-1) would be bounded by exp(2 sum_prime 1/p) because -log(1-1/p)<=2/p; but each finite product contains all 1/m for m<=X and hence dominates the divergent harmonic sum H_X. Therefore |S_j| is unbounded along a subsequence, completing the full existential quantifiers of the theorem.

### Height cost and important non-transfer boundaries

Since 3 and Q are coprime and divide n-a,

    3Q | n-a,    n-a >=3Q>3(a/2)^|S|.

Thus concentrating arbitrarily many target primes **pays** by increasing n; the construction is not the strict primorial n=P(Y) and supplies no bounded-weight subsequence. In #102's bin P=a/2, the capacity c_3(n,P) is at least |S|; its n-dependent bound is not falsified. #105 explicitly assumes each candidate mark is L-rough for large L, which is false here because 3 divides n-a. #97's per-p j-window blocker injectivity is unaffected: the same blocker is reused for **different p at the same a**, not twice within one p window. No historical novelty is asserted.

## Reproduction / checks

    python3 research/single-owner-delay/check.py
    python3 -O research/single-owner-delay/check.py

Both modes passed 16 CRT endpoints (stages j=1..8 and one distinct exact CRT lift each), 476 delayed-prime incidences, full direct greedy-prefix scans, exact non-acquisition checks, height divisibility and parity/residue boundary controls. Stage counts are 2,3,6,10,19,32,60,106 primes. The finite regression does **not** certify the infinite Euler argument.

**Certification:** No new Lean declaration; no Lean 4.36.0 exit-zero build, axiom audit, or independent kernel replay claimed. Research PR only. **Next flip:** restrict actual owner capacity by cofactor roughness and CRT height while retaining the owner timestamps and selected reciprocal weight; if the analytic candidate supply is restricted to actual strict primorials or L-rough marks, establish those conditions separately. Mere uniform constant charge per blocker is impossible.
