# Retiring early owners at the same endpoint

**Status:** finite rational arithmetic and actual-ledger transport in
EarlyOwnerRetirement.lean. The exact source blob
a45246f681ddc5f9a6bc5ff7725ebbba5b78a462 passed a local Lean 4.36.0
warning-as-error audit with ten named standard-axiom reports. Remote
exact-head CI remains a separate gate. The asymptotic deduction below is **conditional on the written
analytic estimates in PR #170**. It is not a proof of divergence, an
exact-primorial-only result, a novel sieve, or a bounded full-cost
construction.

Base: PR #170 at deb2c3e28072df1039362bb48830a32bca002c7f.
The imports SeedRetirement and AcquisitionFixedPoint remain unchanged.
The ledger determines the actual strict anchored scan: offset zero is
included without charge; every charged offset satisfies 0<b<n.
No endpoint average is substituted.

## Finite theorem

Let tau(q)=b be the actual owner of a prime q. For a list of distinct
later offsets d with b<d<=H<n and q dividing n-d,

\[
\#\{d\}\le\left\lfloor\frac{H-b}{q}\right\rfloor.
\]

The common-endpoint incidence q dividing n-b makes d-b a positive
multiple of q. There is no extra row at b. The proof translates both
endpoint and offset by b and applies the existing seed progression.
Primality is needed only to obtain incidence from the ledger; the
arithmetic count works for every q>0.

For rational row weights w(d)<=C with C>=0, the theorem is

\[
\sum_d w(d)\le C\left\lfloor\frac{H-b}{q}\right\rfloor.
\]

If a row carries several target primes p, its weight is the **sum** of
their reciprocal weights. No injection from target pairs (p,j) into
offsets d is assumed. Summing over all labels of b gives an upper
envelope for every legal assignment, with repeated appearances charged.

The file proves the exact same-endpoint implication

\[
E\ge0,\quad L_b\le E\ (0<b\le B,\ b\text{ selected})
\quad\Longrightarrow\quad
\sum_{\substack{0<b\le B\\b\text{ selected}}}L_b\le EB\,W(n).
\]

Here W(n) is the imported FULL ledgerCost, whose support counts actual
positive selected offsets once. The intermediate inequalities are
#early <= B sum_early(1/b) and sum_early(1/b)<=W(n).
The envelope E is explicit, not a newly asserted sieve estimate.

Named declarations:

- shifted_owner_hit_card and ledger_owner_hit_card;
- shifted_owner_mass_cap and owner_label_family_cap;
- early_card_le_cost and earlySupport_cost_le;
- early_owner_mass_le_full_cost;
- shifted_control, chronology_is_required, rational_row_control.

## Written consequence of the #170 analytic estimate

Use #170's notation

\[
X=\log n,\quad u=\log P,\quad Z=X^A,\quad
J=\lfloor(\log X)^2\rfloor,\quad H=2JP,\quad
M(P)=\exp(\kappa u^3/X^2).
\]

The complete prime blocks satisfy u>=4X^(7/8), 2P<=n^(1/3).
Put K_0=ceil(X/u). For one selected b, the product of its distinct
prime labels divides n-b, hence for z>1

\[
\sum_{\substack{q\mid n-b\\q\text{ prime},\,q>z}}\frac1q
\le\frac{X}{z\log z}.
\]

Split the eligible blocker labels at M(P). For Z<q<=M(P), use #170
equation (1), the WRITTEN two-coordinate upper sieve. After multiplying
row mass by the block normalization u log Z/J, the contribution of one
owner is O(X/(Z log Z)). This sieve estimate concerns the cofactor and
does not depend on which owner holds q.

For q>M(P), the exact shifted count and row cap K_0/P give
unnormalized incidence at most 2J K_0/q. The row cap retains every
target prime on the offset; their distinct product divides n-d.
After normalization, one owner's contribution is at most

\[
\frac{2uK_0(\log Z)X}{M(P)\log M(P)}.
\]

On a sequence with the SAME full cost W(n)<=C, all positive owners
b<=B therefore carry normalized block incidence at most

\[
O\!\left(\frac{CBX}{Z\log Z}\right)
+\frac{2CBuK_0(\log Z)X}{M(P)\log M(P)}. \tag{*}
\]

For any fixed L>=0 choose B=X^L and A=L+1 (or any larger fixed A).
The first term is O_C(1/log X). The second tends to zero uniformly in
these blocks because log M(P)>=64 kappa X^(5/8) dominates every fixed
power of X. There are O(X) blocks, so their total contribution is o(X).

Thus **every fixed polynomial in log n of the positive-owner prefix
can be retired**, in addition to the anchor, after choosing the fixed
roughness exponent accordingly. Constants in #170's written supply
depend on this fixed A. Letting A grow with n is not justified by the
fixed-A estimates.

The sieve, prime-product logarithmic bound and limit estimates in this
section are WRITTEN, not Lean-certified. The finite theorem certifies
how these premises attach to the actual common-endpoint ledger.

For clarity in the #170 moment argument: a fundamental-lemma error
at a fixed sieve level need not itself tend to zero. The displayed
o(1) follows by first fixing an arbitrary error tolerance, then choosing
a sufficiently large fixed level for that tolerance, and finally taking
n sufficiently large. The level may not silently grow with n under a
fixed-level discrepancy theorem.

## Exact remaining wall

The joint weighted Hall deficit among owners beyond every fixed
polylogarithmic prefix is still uncontrolled. In particular this does
NOT prove the cross-prime/shared-owner o(log n) excess in #170.
The large CRT single-owner adversaries are compatible: a bounded
finite prefix at a huge endpoint is not a bounded full sum.

The next flip is a feasible weighted allocation on the residual actual
row-owner graph at the same n, with sublinear total excess. Any
separately supplied rounding theorem has its own certification scope.

## Controls and verification

The independent Python replay compares literal gcd and prime-reservation
scans for every n=2..400. After recovery of the local execution environment, normal and optimized
modes both passed 41,484 shifted fibres, 10,157 rational label capacities,
20,237 actual target rows and 28,997 early-owner budgets. The dedicated
CI repeats both modes.

The chronology falsifier includes the owner's own row: n=31,b=1,q=6,
H=19 gives four divisible offsets 1,7,13,19 but (H-b)/q=3.
This is a hypothesis-deletion arithmetic control, not a prime-6 claim.
The rational perturbation uses three rows each weighted 1/5+1/7;
caps that count only 1/5 underpay. The actual n=6 convention check
has anchored cost 6/5 and unanchored cost 61/30.

Reproduce from the repository root:

    bash research/check-early-owner-retirement.sh

This is a standalone Lean 4.36.0 audit, not a full Mathlib Lake build.
It checks imports and the new module with warnings as errors, rejects
proof placeholders and new axioms, and requires all ten named axiom
reports to use only propext, Classical.choice, Quot.sound or none.
The local exact-source receipt is in early-owner-evidence/verified-local.log.
CI must be read at the exact commit; #170's earlier green run does not
certify these new declarations. No merge or external submission.
