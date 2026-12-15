# Fractional cuts and whole-row owner assignment

**Status: WRITTEN conditional bridge.** The finite rounding and flow
facts used here are classical donors, not new theorems. This note is
not a Lean certificate of either donor or of the analytic estimates
in AllEndpointSeedRetirement.md. It leaves the arithmetic Hall-cut
bound open. It applies to the same strict anchored endpoints as #170.

## 1. The actual graph, with one global capacity per owner

Fix one integer n. Take exactly #170's good rows r=(P,p,j), not a
relaxed arithmetic model. A row is adjacent to the actual positive
selected offset b if some legal earlier blocker prime q has
tau(q)=b and q divides floor(n/p)-j. Its inequalities include

    0 < b < d(p,j) < H=2JP,   Z<q<p/R.

Thus every row has a neighbor. Give it weight

\[
w_r=\frac{u\log Z}{Jp},\qquad u=\log P,
\]

and give each owner the SINGLE global capacity

\[
c_b=\frac{X}{\sqrt{\log X}\,b},\qquad X=\log n.
\]

Do not allocate a fresh copy of c_b independently to each prime
block. A fractional assignment has x_(r,b)>=0, supported on actual
edges, with sum_b x_(r,b)=1 for every row. Its owner load is
L_b=sum_r w_r x_(r,b), summed over all blocks. Define

\[
E_{\rm frac}=\min_x\sum_b(L_b-c_b)_+,\qquad
E_{\rm whole}=\min_\sigma\sum_b(C_b^\sigma-c_b)_+.
\]

These are finite optimizations at this n. The same owner may be used
in several blocks and may hold many prime labels.

## 2. Exact finite cut expression (classical)

A source-to-row-to-owner-to-sink network has source capacities w_r,
owner-to-sink capacities c_b, and unconstraining capacities on legal
row-owner edges. Max flow/min cut gives

\[
E_{\rm frac}
=\max_{U\subseteq {\cal R}}
\left(\sum_{r\in U}w_r-\sum_{b\in N(U)}c_b\right)_+.
\tag{1}
\]

To see the excess formulation, first route the maximum mass without
overloading owners. Any remaining row mass may be sent to a legal
neighbor. This raises total excess by at most the unserved mass.
Conversely, deleting excess from any fractional assignment leaves a
feasible flow of value at least total demand minus that excess.
The two inequalities identify the optimum. Nonempty neighborhoods
are essential.

The cut must use the complete neighborhood of a subset U in the
ACTUAL graph and the same global capacities. Arbitrary choices of one
prime per row, a relaxed graph, or independently priced blocks change
the optimization problem.

## 3. A classical additive rounding donor

For each block separately, take the restriction of any fractional
assignment and denote the fractional load of owner b by L_(b,P).
There is a supported whole-row assignment with load at b at most

\[
L_{b,P}+\max_{\substack{r\text{ in block }P\\x_{r,b}>0}}w_r.
\tag{2}
\]

An empty support has maximum zero. The mechanism is the standard
sorted slot matching argument: order an owner's supported rows by
nonincreasing weight, split their fractional assignment into slots
of total assignment at most one, and match each row to one of its
incident slots. Fractional matching supplies Hall's condition.
All slots except the last are full. Each matched row after the first
is paid by the preceding full fractional slot, leaving only one
largest-row allowance per owner.

This is the additive form of Shmoys and Tardos, *An approximation
algorithm for the generalized assignment problem*, Mathematical
Programming 62 (1993), 461-474, Theorem 2.1 and its proof/extension to
different machine bounds:
https://www.cs.cornell.edu/people/eva/Approx.Algorithm.Generalized.Assignment.Prob.pdf

The donor transfers its proof plan. No Lean status is inherited from
the source, and no mathematical priority is claimed for the donor.

## 4. Its rounding error is sublinear under #170's written input

Within a block, every row weight is at most u log Z/(JP). Split the
incident owners at **2P/(RF)**. The factor two is necessary.

Early owners have b<2P/(RF), so their number is at most
2P W(n)/(RF). Their additive rounding error is bounded by

\[
\frac{2u\log Z}{JRF}\,W(n).
\]

For every later incident owner b>=2P/(RF), its legal witness satisfies

\[
P^-(n-b)\le q<p/R\le2P/R\le F b.
\]

Since b<H and n is sufficiently large, n-b>F b. This is exactly the
proper selected range of #170's localized mass S_loc, whose lower
endpoint P/(RF) is smaller. There are at most H S_loc such owners.
Their additive rounding error is therefore at most

\[
2u\log Z\,S_{\rm loc}.
\]

Using the WRITTEN bound (3) of #170,

\[
S_{\rm loc}\ll \frac{X^2(\log X)^2}{u^4},
\]

and summing over complete dyadic blocks, whose u values are spaced by
log 2 from u_0=4X^(7/8) to X/3, yields

\[
\begin{split}
{\cal R}(n)
&\ll_A
 \frac{W(n)}{JRF}\,X^2\log X
 +X^2(\log X)^3\sum_{u\ge u_0}u^{-3}\\
&\ll_A
 \frac{W(n)X^{-13/4}}{\log X}
 +X^{1/4}(\log X)^3.
\end{split}
\tag{3}
\]

Here J is comparable to (log X)^2, R to X^(1/4), and F to X^5.
Consequently R(n)=o(X) at EVERY actual endpoint: the elementary bound
W(n)<=H_(n-1)<=1+log n=1+X makes the first term
O_A(X^(-9/4)/log X). Bounded full cost is not needed for this rounding
comparison; it is still the hypothesis in #170's contradiction route.
No endpoint-density statement is used.

After rounding block by block, add each owner's loads over all blocks.
For nonnegative e, (L+e-c)_+ <= (L-c)_+ + e. Summing gives the exact
comparison, with the written estimate (3) supplying its asymptotics:

\[
E_{\rm frac}\le E_{\rm whole}
\le E_{\rm frac}+{\cal R}(n)
=E_{\rm frac}+o(X).
\tag{4}
\]

Thus rounding is not a separate asymptotic obstacle once the named
written localized-sieve premise is supplied. The remaining sufficient
claim is the weighted cut bound in (1), o(X), on the actual same-n
graphs along bounded-full-cost endpoints.

## 5. What remains unproved

No such cut bound is proved here. Indeed, under the hypothetical
bounded cost and #170's written Omega(X) supply, the cut U=all rows
already has Omega(X) deficit, because total owner capacity is at most
X W(n)/sqrt(log X)=o(X). Proving that arithmetic forbids this situation
is the substantive task; max flow cannot do it by itself.

An abstract graph with a huge cut is not a counterexample to Erdős
460. A bounded prefix does not certify bounded full cost. Averaging
cuts over endpoints does not discharge this quantifier. The present
note only removes the possible extra loss of converting a fractional
owner allocation into a legal whole-row assignment.

Finite falsifier for zero-error rounding: one unit-weight row adjacent
to two owners with capacities 1/2 each has fractional excess zero and
whole-row excess 1/2. The additive allowance in (2) cannot simply be
deleted. Conversely, one row of weight 1 adjacent to one owner of
capacity 1 is a tight positive control. These arithmetic examples are
not asserted to be actual #460 graphs.

No merge, registry action, submission, or unconditional full theorem
is claimed.
