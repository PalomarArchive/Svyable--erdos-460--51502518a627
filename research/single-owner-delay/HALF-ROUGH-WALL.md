# Sharp half-rough boundary: unbounded delayed first-eligible hits

**WRITTEN theorem, COMPUTATIONAL exact regression. Not Lean-certified; not a solution or counterexample to full Erdős #460.**

## Pin / exact residual target

Canonical `Svyable/formal-conjectures` main AGENTS.md blob `0e9ed03d43828254182649b4f99e02c3832305dd`; own `Svyable/erdos-460` root `Challenge.lean` blob `919ec12a277f34309fce2759a45abf791d7ee6ec`; this PR extends existing #113 at head `1dd5a380cbc9d049dc5024509008d8fe28ebc3c7` (base main `f1f50e81bb4cd59aa74103974ea60395b4770859`). Full target unchanged: for **both** strict greedy initial conventions, prove `W_b(n)=sum_(1<=d<n, selected)1/d→∞` pointwise, or a valid whole-weight bounded subsequence. A statement about one wheel, rough part, density-one endpoints, or finite prefix is not the full target.

Read live PRs #102, #104, #105, #111, #113, #115, #116, #117, #119 and their scope notes. In particular #104's half-rough inclusion requires every prime factor of n-d to be **strictly greater than d/2**; #119's first-hit certificate is lower than the actual greedy set. This construction tests the *exact boundary just below* d/2, with all target primes' first anchored-eligible occurrences at the same d. It does not transfer Lean proof status.

## Theorem (written, unconditional, existential finite family)

For every K>=1 there exist an odd prime q, integer a=2q+1, an even integer n>a², and a set S of at least K distinct primes p with q<p<2q-1, satisfying:

1. The least prime factor of n-a is exactly q=(a-1)/2. In particular n-a is free of every prime <q.
2. gcd(n,a)=1, so offset a is *anchor-eligible*. Offset 1 is selected in both strict greedy conventions, and q divides n-1, hence q has actual positive owner 1.
3. Each target p∈S divides n-a and n mod p=a-p, with unique earlier positive p-hit b=a-p (4<=b<q). This b is even. It is excluded by the anchor in the anchored convention; in the unanchored convention offset 2 is selected, owns the factor 2, and rejects b. Thus p remains unacquired up to offset a in **both** conventions. For the anchored convention, a is its *first anchor-eligible hit*.
4. Offset a is rejected in both conventions solely for the purpose of this proof by its shared factor q with the already-selected n-1. Consequently one actual blocker q at owner 1 explains at least K distinct delayed-prime incidences (a,p), all with p>a/2.

'By q' is a verified rejection witness, not a claim of **unique** witness; other primes or owners could also block a. No bound on W_b(n) is implied.

### First-principles prime supply

For every K there exists a prime q with at least K primes in (q,2q-1). Otherwise each prime q has at most K+1 primes in (q,2q) (at most one additional prime is 2q-1). Enumerate primes q_1<q_2<... . Then for all sufficiently large i,

    q_(i+K+2) >= 2*q_i.

Iteration on the K+2 residue classes makes q_(r+t(K+2)) grow at least geometrically in t, forcing ∑_prime 1/p<∞. This contradicts Euler's elementary prime-reciprocal divergence: if ∑_prime 1/p converged, finite Euler products ∏_(p<=X)(1-1/p)^(-1) would be uniformly bounded since -log(1-1/p)<=2/p, but the products dominate the harmonic partial sums ∑_(m<=X)1/m, which diverge. No PNT, Bertrand, prime progressions, or external inputs.

### CRT construction (explicit compatibility)

Choose q with |S|>=K, set a=2q+1, S={p prime:q<p<2q-1}. The moduli in the following congruences are pairwise coprime:

    n≡0 (mod 2);
    n≡1 (mod a);
    n≡1 (mod q);
    n≡a (mod p)            for every p in S;
    n≡a+1 (mod ell)        for every odd prime ell<q with ell∤a.

Indeed a is odd and q∤a; any target p satisfies a/2<p<a and therefore p∤a; all additional ell are chosen coprime to a. CRT gives a progression of solutions; take n>a².

Now q|n-a since a≡1 mod q. For ell<q, if ell=2 then n-a is odd; if ell|a then n≡1 mod a gives n-a≡1 mod ell; otherwise n≡a+1 mod ell gives n-a≡1 mod ell. Thus q is the **least** factor of n-a, an exact strict boundary of the half-rough forced-inclusion hypothesis. Each p∈S divides n-a and n mod p=a-p because p<a<2p. The only earlier positive p-hit is b=a-p: it is even and >=4 because p<2q-1=a-2. In anchored greedy b is forbidden since 2|gcd(n,b). In unanchored greedy 1 is selected, then 2 is selected (consecutive marks), and every even b>=4 is rejected by that earlier selected even mark. So p has no earlier accepted owner. Finally q|n-1 and q|n-a, and 1 is selected, hence a is rejected in both greedy conventions.

The excluded terminal prime p=a-2, when prime, is important: it would hit at b=2, which is selected in the **unanchored** convention and could acquire p. This is the exact boundary falsifier. It is harmless to the unbounded supply since at most one prime is excluded per q.

### What this does and does not kill

- It falsifies an absolute capacity limit for one acquired prime even when all its delayed target-prime hits are **first anchor-eligible hits** and the common mark is almost half-rough.
- It demonstrates the strictness of #104's half-rough cutoff. It does **not** contradict #104: q=(a-1)/2 is *strictly below* a/2.
- It is compatible with #102's genuine height-sensitive product cost: `q·∏_(p∈S)p | n-a`, so `n>a` must grow exponentially in |S|. This CRT-height expenditure is not bounded and is why no pointwise W(n) result follows.
- It does **not** meet #105's short L-rough window hypotheses, even though the specific mark is q-rough: the candidate offsets and first-hit bins have their own scales.
- It does not negate #119's all-child peeling rule or certified first-hit minorant. Offset a has an earlier eligible q-hit at 1 and is therefore not first-round certified.

## Reproduction

    python3 research/single-owner-delay/check_half_rough.py
    python3 -O research/single-owner-delay/check_half_rough.py

Actual local output: `PASS: 48 exact CRT endpoints, 452 repeated delayed-prime incidences, maximum=20; both greedy conventions, boundary and perturbation controls`. The checker uses direct gcd greedy prefix scans for each explicit endpoint and both conventions; large-integer CRT consistency; first eligible occurrence and nonacquisition; exact least-prime checks, two CRT lifts per q; and the terminal p=a-2 falsifier. Exact arithmetic with exceptions retained under -O. These tests support the finite construction but not the infinite Euler step or any unrestricted divergence.

**Next highest-leverage missing lemma:** an aggregate, endpoint-height-aware positive-owner capacity bound that survives this family, identifies actual accepted weight (not merely candidate incidence), and works over the whole strict middle band. The full all-n pointwise divergence/whole-weight bounded subsequence remains OPEN. Lean 4.36.0 kernel, transitive axioms, independent replay and exact-head CI are unrun for this new written theorem; no solution, registry entry or submission is claimed.
