# Cross-prime blocker capacity at a single endpoint

**Status: WRITTEN exact finite theorem + COMPUTATIONAL regression. Not Lean-certified; not a solution or falsification of Erdős #460.** No external literature search, Palomar action, or historical priority claim.

## 1. Spec pin and nonduplication

* Canonical Svyable/formal-conjectures main AGENTS.md blob `0e9ed03d43828254182649b4f99e02c3832305dd`. Research base Svyable/erdos-460 main `4f410df0fdccd9ab2bbe7ccd7735338f808b9786`; root Challenge.lean blob `919ec12a277f34309fce2759a45abf791d7ee6ec`, Lean/Mathlib 4.36.0.
* **Full unchanged target:** for each of the two greedy conventions, with **strict** offsets 1 <= a < n and selected marks n-a pairwise coprime, prove the whole reciprocal weight W_b(n)=sum_(a selected)1/a tends to +infinity as n tends to infinity; or exhibit an unbounded sequence of n with bounded **whole truncated weight**. Rough-only, proper-only, density-one, and a bound just along primorials are not replacements.
* Backwards gap ledger: (1) supply of many anchor-eligible prime-hit candidates at one n (PR #97, partly written analytic); (2) actual early prime acquisition versus rejection; **(3) global reuse of a single already-acquired blocker q across different target primes p**; (4) convert that restriction and full CRT/causal data into a uniform accepted reciprocal-mass lower bound, or explicit bounded-weight counterexample. Item 3 is the bounded attack here. PR #97 certifies distinct q across short *j indices of one p*, but does not cap use of q across *different* target p. PR #99 concerns two blockers sharing one owner, not two targets sharing one blocker. The capacity notes on main contain related first-order factor-count estimates; this note supplies the exact joint window/prime-product bound and tests its sharp boundaries. No status is inherited from a neighboring bridge.

## 2. Exact theorem (finite, unconditional)

Fix n>=2, P>=2 and integers 1<=L<=U<n. Fix a prime q<n. Let

    I_q = {(a,p): L<=a<=U; p prime; P<=p<=2P; p!=q;
                   p | (n-a); q | (n-a)}.

Define the exact per-offset factor budget

    c_q(n,P) = max {r>=0: q*P^r < n},

which exists because q<n and P>=2. Then

    # I_q <= (floor((U-L)/q)+1) * c_q(n,P).             (CB)

The stronger pointwise fact is that each fixed a appears in at most
c_q(n,P) pairs. In particular if q*P^2>=n, each fixed a contains at
most ONE distinct target prime from [P,2P]. If in addition U-L<q,
there is at most ONE pair in I_q. Both thresholds are sharp as
hypothesis boundaries.

**Proof.** The set of a with q|(n-a) lies in one congruence class
modulo q. Distinct such a differ by at least q; hence at most
floor((U-L)/q)+1 occur in the interval. Fix one such a and let
p_1,...,p_r be the distinct prime labels in I_q over a.
Their product and q are pairwise coprime. As every one divides
n-a, the product q*prod_i p_i divides n-a. Consequently

    q*P^r <= q*prod_i p_i <= n-a < n.

So r<=c_q(n,P). Sum over offsets. This argument requires **distinct
prime labels** and **q!=p**, neither of which can be silently dropped.
There is no probabilistic independence, distributional input or
long-range application in this proof.

## 3. Actual chronological owner refinement

Under the anchored greedy scan, let b(q)>0 be the earlier selected
owner of a prime q. If q blocks a later rejected candidate a, then
q divides n-b(q) and n-a, hence q divides a-b(q) and a>b(q).
Thus a=b(q)+tq for some integer t>=1. Define

    H_q(L,U;b) = # {t>=1: L<=b+t*q<=U}.

This is an exactly computable integer, zero whenever U<b+q.
Replacing the coarse residue count in (CB) gives the stronger
**actual-owner necessary capacity**

    # {pairs (a,p) assigned to q} <= H_q(L,U;b(q))*c_q(n,P).   (AC)

For any collection D of anchor-eligible hits (a,p) of distinct
target primes p in [P,2P] *not yet acquired at a*, the greedy
rejection rule supplies an earlier owner q!=p. Choosing one q per
hit yields the exact demand inequality

    #D <= sum_(q in actual positive-owner pool) H_q*c_q.          (D)

This last application uses the existing greedy dichotomy (PR #97);
it is a mathematical deduction, **not** a certified import from an
unmerged Lean branch. The factor bound is global across distinct
p, unlike the single-prime j-window injection. It makes no claim
that the right-hand side is small; a large pool of earlier q can
satisfy (D) without forcing selected mass.

**Important:** An initially owned q|n cannot block an
anchor-eligible a, since q|n-a then would imply q|a and gcd(a,n)>1.
Do not count anchor-owned q as positive owners in (D).

## 4. Sharp tests and falsifiers

* **Same-offset reuse really occurs in the greedy algorithm.**
  n=397, q=11 has selected owner b=1 because 11|396=n-1.
  At a=12, n-a=385=5*7*11 and the anchor admits a, but the
  owner at 1 blocks it. With P=5,L=U=12, I_11 consists of
  (12,5),(12,7); c_11(397,5)=2. Equality in (CB)/(AC).
  Here 11*5^2=275<397, so the high-q one-target conclusion is
  correctly inapplicable.
* **Width must be strictly less than q.** n=43, q=7,
  P=3, L=1, U=8: marks 42 and 35 contain respectively
  p=3 and p=5 alongside q=7. Thus I_q contains
  (1,3),(8,5), despite 7*3^2=63>=43. Both offsets are
  congruent modulo 7; U-L=q, not <q. In the actual anchored
  greedy scan 1 is selected and 8 is rejected by its q=7.
* **A high-q singleton is possible.** n=89, q=11, P=5,
  L=U=12, n-a=77=7*11; one target p=7.
* **Dropping q!=p is false.** For n=12,a=7,q=p=P=5,
  there is a target p=5 dividing n-a=5 but c_5(12,5)=0;
  the product charge would count the same prime twice.
* **Allowing repeated labels is false.** n=65,a=10,
  n-a=55=5*11, q=11, P=5, c_q=1. Artificially counting
  p=5 twice would violate (CB).

Exact replay (no floating point, `require` remains active under `-O`):

    python3 research/cross-prime-blocker/check.py
    python3 -O research/cross-prime-blocker/check.py

Both passed 86,292 bounded exact capacity instances (n=10..239,
several prime blocks and random finite windows), in addition to
the real greedy and negative/boundary fixtures above. An additional 56\nactual-greedy (n,P) configurations checked 311 delayed target hits\nagainst chosen earlier owners and the full summed bound (D),\nwith all anchor-coprime conditions enforced. These are
finite regression checks, not a proof of the unrestricted theorem.

## 5. Remaining flip and verification boundary

To convert (D) into #460 one must **uniformly** compare actual
candidate demand with the capacity of positive owners available
*by their actual acquisition deadlines*, under a putative bounded
whole weight W_b(n). The crude right side may be enormous. The
high-q capacity c_q<=1 becomes useful only when q*P^2>=n
and a suitable **short absolute** window of width <q contains
the candidates. Passing from PR #97's j-index window to this
absolute-offset window requires new bookkeeping; they are not
interchangeable. Product and causality alone do not prove
pointwise divergence, even along primorials.

The next best-first attack is a localized capacity-vs-demand
inequality that retains the realized endpoint n and selected-owner
offsets b(q), or a genuine CRT-height bounded-weight sequence
falsifying the full claim. If the conditional bridge from
eligible hits to D is formalized, its direction is from proved
positive owner-budget deficit to full accepted-weight growth;
the deficit itself is **OPEN**. Nothing here implies it.

No new Lean theorem is asserted. Required before **PURE**
status: Lean 4.36.0 exact-head `-DwarningAsError` exit 0,
zero reachable admissions, `#print axioms` with only
`propext`, `Classical.choice`, `Quot.sound`,
and independent kernel replay. No external submission.
