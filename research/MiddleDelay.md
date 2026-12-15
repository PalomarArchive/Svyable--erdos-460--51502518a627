# Delayed-prime blocker reuse: a local injection, not a global budget

**Status: finite theorem and exact obstruction.** No solution of full strict divergence or of bounded primorial middle mass. Base main `2dd20eeff17a6455433680dd3c74eb99b758ef57`; #43 supplied pin `4615315803303240d40ed0b18f5d8ad61520fbdc`, observed live head `72e67ff67ed28a400afadac8103fb898c4b7a89d` (Escape.md, EscapeCore.lean and escape.py identical blob SHAs at both). #44 observed exact head `4f6aea1b7b177bd998f472df5226fff229e75773`; its bracket has not been transported from the profinite covariance model. No external submissions, issue, contact or merge. No priority claim.

## The finite theorem

Let n be a multiple of the primorial P(Y), Y≥2, and consider actual anchor-eligible rejected offsets d in an interval [L,H] contained in (0,n). Let p>Y be an odd prime acquired at a later selected offset a, and restrict to d<a with p dividing n-d. Every such d has a blocking prime q>Y belonging to an earlier selected owner. It cannot be p: the earlier owner and the owner a are different and their marks are pairwise coprime. The anchor is excluded by eligibility. All offsets are odd.

For a fixed p, any assignment d↦q(d) of blocking primes is injective when H-L<2p(Y+1). Indeed, two distinct hits d<e sharing q force p and q to divide e-d. Since p,q are distinct primes and the difference is even, 2pq divides e-d, so e-d≥2pq≥2p(Y+1). This also proves the corresponding minimum separation of any two hits. The theorem in MiddleDelay.lean abstracts actual prime assumptions to coprimality and divisibility. It does not rely on the sieve or transfer the status of #43's written analytic argument.

## The obstruction (cross-prime aggregation fails)

Take Y=19, n=P(19)=9699690, D=floor(sqrt(n-1))=3114. The actual anchored scan accepts offsets 31,307,1271 and rejects the anchor-eligible offsets 149,1093. Each rejection has exactly one earlier conflicting mark: offset 31, gcd 59. The prime 79 divides n-149 and n-307; prime 89 divides n-1093 and n-1271. Thus each later owner has a previous hit, at distance 158 or 178, well within its own local injection window, but both explanations necessarily reuse the very same blocker 59 at offset 31. In particular the local injection cannot be summed across acquired primes with multiplicity one, even if earlier rejected offsets themselves are distinct. A second example at Y=17 reuses a single rejected offset 101 for two different delayed primes.

The direct prefix scanner and distinct-hit obstruction are kernel-reduced in Lean 4.36.0 (the latter axiom-free). The scanner is a direct executable recurrence, not a new general equivalence theorem against Finite.Greedy. Independent Python gcd and prime-event scanners agree on the entire strict middle through D for both examples and check the unique prime/owner assignments. No asymptotic inference from these finite cases.

## Exact remaining obligation

Write M(Y) for the strict middle weight and H_a for #43's qualifying assigned reciprocal-prime mass at each middle owner a. Conditional on the written simultaneous-prefix sieve lower bound, a sufficient positive-primorial result remains: for some positive T(Y)=o(log Y), for every sufficiently large natural Y there exists an actual witness assignment such that

    sum_{a selected, Y<a, a²<P(Y)} max(H_a - T(Y)/a, 0) = o(log Y)

uniformly as Y→∞. Local injectivity alone cannot establish this because the same q may support different p and different rejected d. It must be supplemented by a global reuse-capacity estimate weighted by the actual owners (or a different mechanism). Conversely a bounded subsequence of M would refute full divergence using #43's written uniform tail; positive divergence of M alone would not prove the all-input theorem.

## Reproduce

`bash research/check-middle-delay.sh` (pinned Lean 4.36.0, no Mathlib or network dependencies). Checks every named theorem's transitive axioms and runs both exact Python scans under normal and optimized Python. This branch is based on main, not either unmerged research branch.
