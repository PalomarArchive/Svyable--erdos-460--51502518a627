# Erdős #460: geometric contraction in the actual acquisition forest

**PURE:** eleven finite Lean theorems on the pinned Lean 4.36.0 toolchain.
No asymptotic resolution, priority claim, or new axiom. This extends
PR #244 (parent commit f4ee97fe02b024973561ef397f97019fb81293eb),
using its exact first-residue iff and the main-branch acquisition ledger.

## Exact definition and theorem

Write r(p) = n mod p, k(p) = floor(n/p), and tau(p) for the actual
acquisition time. For primes q < p < n, a debt edge p -> q means
q | k(p) and tau(q) < r(p). By FirstResidueDescent this is precisely
a possible blocker of the first p-hit. Every late p (p < tau(p)) has
such an edge. Choose an anchor blocker if the first residue fails
anchor coprimality: PriorityDebt requires that tau(q)>0 implies
gcd(n,r(p))=1. The proof of existence works even for odd endpoints
and does not assert that an arbitrary blocker is a priority blocker.

The exact edge gap satisfies q | (r(p)-tau(q)). If q is itself late,
then r(p) >= tau(q)+q > 2q, so p>2q for **every endpoint**.

When n is even and the edge has anchor priority, tau(q) and r(p)
are odd for a late parent q, and q is an odd prime. Hence
2q | (r(p)-tau(q)), yielding p>3q. If q's own first residue is
also anchor-coprime, its acquisition displacement tau(q)-r(q)
is a positive even multiple of q. Thus

    r(p) >= tau(q)+2q >= r(q)+4q,
    p > 4q+r(q).

This additional gain needs the parent's first-hit eligibility;
it does not follow from the earlier root-fibre factor-two contraction.

## Chain theorem

Every late p reaches an early prime s, through a finite priority
chain p -> ... -> r -> s with r still late and tau(s)<=s. This is
proved by strong induction on primes; no branching or termination
assumption is imported. For k internal late-to-late edges (the final
edge to the early root is excluded), the following are kernel-checked:

    all endpoints:       2^k*r <= p
    even endpoints:      3^k*r <= p
    even endpoints:      4^k*(3*r) <= 4*p

The last inequality follows because every internal edge except possibly
the last has a parent with a further late parent, hence positive
priority and an eligible first residue. For k>=1 it reads
3*4^(k-1)*r <= p. No chain can have comparable internal late
ancestors in one dyadic shell. This is an exact capacity bound for a
single dependency path; it is NOT a bound on the number or total
weight of branches.

## Independent replay and falsification

Both regular and optimized Python runs use an independently
factorized greedy scan and cross-check the complete selected
sequence against direct GCD scans for n=2..1000.
43,797 late primes; 50,384 debt edges; 46,932 priority edges;
4,176 late-to-late debt edges; 2,435 even priority late-to-late
edges; 3 even eligible-parent four-factor edges; 44,094 reachable
terminal/depth pairs. All tested inequalities and reachability
checks passed. The maximum observed even internal depth was two.

Explicit nonvacuity at n=986:

    prime:        71   13   3   2
    owner tau:   915   37   5   0
    first hit:    63   11   2   0

Priority chain 71 -> 13 -> 3 -> 2: two internal late-to-late
edges. 71 > 4*13+11; 13 > 3*3. Anchor 2 is early and costs no
positive selected reciprocal weight.

Counterexamples (genuine greedy history, not relaxed schedules):
* n=302, p=19, q=5: priority internal edge, tau(q)=7, r(q)=2
  is anchor-ineligible, and 19<4*5. The last factor-three edge
  cannot uniformly be upgraded to factor four.
* n=254, p=17, q=7: actual debt edge, tau(q)=9, r(p)=16.
  The first hit is anchor-ineligible, so this is not a priority edge.
  17<3*7. Priority is essential.
* n=549, p=19, q=7: actual late-to-late edge, tau(q)=10,
  and 19<3*7. Evenness is essential.

## Scope and next bridge

The quotient graph has bounded chain depth, but an early root or
late node may still have many children. Existing root-fibre and
reuse-capacity work already disproves unrestricted per-root mass
bounds and gives cofactor-product bounds on individual columns.
The contraction theorem does not fix that branching problem, does
not control zero-anchor mass, and does not imply divergence.

The next specific research obligation is a same-endpoint bound on
the total reciprocal weight of branching children in the priority
graph, with a height-sensitive treatment of the root fibres. Only
such a theorem (and a transfer from prime weight to actual selected
offset weight) could make this chain capacity relevant to the
full pointwise divergence problem.

## Reproduce

    tmp=$(mktemp -d)
    lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean
    LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/FirstResidueDescent.olean" research/FirstResidueDescent.lean
    LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/FirstResidueChains.olean" research/FirstResidueChains.lean
    LEAN_PATH="$tmp" leanchecker -v FirstResidueChains
    python3 research/check_first_residue_chains.py
    python3 -O research/check_first_residue_chains.py

The new eleven audited declarations use only standard transitive
axioms propext, Classical.choice, and Quot.sound. No claim of a
full project build, independent human review, or green CI until
the exact pushed head has passed.
