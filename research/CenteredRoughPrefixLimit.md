# Centered rough-prefix law: written proof candidate (2026-12-12)

Status: WRITTEN, not Lean-verified, no priority claim or registry submission.
AI-assisted derivation for the Svyable research program. An auxiliary refinement
of the existing rough-prefix bridge, not an answer to pointwise #460.


## Scope correction from the finite-kernel audit

The earlier repository notes `RoughCenteredFluctuations.md` and
`FullVarianceLogShells.md` already contain centered convergence and a
stronger exact CRT row-sign mechanism. In particular the latter gives
tail variance at most the sum of reciprocal squares in the Haar model.
The logarithmic-tail sandwich below is an auxiliary argument; it is not
new ownership of centered convergence or a new strongest L2 bound.

The current formal work is the finite bracketing theorem and normalized
divisor-row theorem in `CenteredBracketing.lean` and
`ExactSieveRows.lean`. Their standalone project is
`research/centered-rough`. The actual CRT instantiation, infinite
limit, and pointwise exceptional-endpoint argument remain separate
formalization obligations. No priority or full-#460 claim is made.

## Exact statements

Let X have independent uniform residues X_p in Z/pZ for all primes p.
For a>=1 define J_a=1 if X_p != a mod p for every prime p<=a, otherwise 0.
Put V(y)=prod_{p<=y}(1-1/p), R_D=sum_{1<=a<=D} J_a/a,
m_D=sum_{1<=a<=D} V(a)/a and Z_D=R_D-m_D.

Then there is a centered nonconstant random variable Z such that Z_D -> Z
almost surely and in L2. For every D>=2 there is an absolute constant C with

    ||Z-Z_D||_2 <= C ( V(2^floor(log2 D)) + D^(-1/2) ).

Also E[Z | X_2=1]-E[Z | X_2=0] >= 5/18, hence Var Z >= 25/1296.
Mertens' product theorem turns the tail bound into O(1/log D), but
is not required for the convergence itself (V(y)->0 follows from Euler).

For any integer D(N)->infinity with D(N)<N and P(D(N))=prod_{p<=D(N)}p=o(N),
the empirical law of the centered integer rough prefixes, over 1<=n<=N,
with the prefix truncated at n-1, converges weakly to the law of Z.
This is not a full-scale D=n fluctuation theorem.

## Finite mechanism

For any finite set of primes P, let Q=prod P, delta=prod_{p in P}(1-1/p).
If X is uniform modulo Q and I is L consecutive integers, put
T=sum_{a in I} 1_{gcd(X-a,Q)=1}. Then

    E T=L delta; Var T <= L delta (1-delta).

Proof: for distinct offsets at distance h the normalized pair correlation
is the product of local factors. For p>=3 those factors equal
c_p (1+1_{p|h}/(p-2)), where c_p=1-1/(p-1)^2; for p=2 the factor
is 2*1_{2|h}. Expand the odd factors into a positive divisor sum.
For each modulus d the number of ordered distinct pairs with d|h is
at most L(L-1)/d: in each row there are at most floor((L-1)/d)
other offsets, since floor(i/d)+floor((L-1-i)/d)<=floor((L-1)/d).
Consequently, after averaging over ordered pairs, the normalized pair
sum is <= L(L-1) times prod_{p>=3} c_p(1+1/(p(p-2)))=L(L-1).
If 2 is present, its 2 cancels the extra 2 in the divisor modulus.
This proves E[T(T-1)]<=L(L-1)delta^2 and the variance inequality.
This finite variance mechanism has known precedent; see sources.

For weights 1/a on an interval within [L,2L), Abel summation expresses
the weighted sum as a nonnegative linear combination of prefix counts.
The coefficients sum to <=1/L. Minkowski and the count variance bound
therefore give centered L2 norm <= sqrt(L delta)/L <= L^(-1/2),
uniformly in the finite prime set and for any initial subinterval.

## Moving cutoffs: dyadic sandwich

On B_k=[2^k,2^(k+1)-1] let T_k=sum J_a/a. Bound it between L_k and U_k
using constant prime cutoffs 2^(k+1) and 2^k respectively.
Both centered L2 norms are <=2^(-k/2). Write H_k=sum_{a in B_k}1/a<=1.
Then

    0<=T_k-L_k<=U_k-L_k,
    b_k=E(U_k-L_k)=H_k(V(2^k)-V(2^(k+1))).

Hence ||T_k-E T_k||_2 <= 3*2^(-k/2)+2*b_k.
The b_k are summable, and their sum from k=K is <=V(2^K).
The geometric series is summable too. Thus the sum of centered blocks
converges in L2 and absolutely almost surely: the sum of their L1
norms is finite. For any incomplete block the same bound holds for
its centered weighted prefix. To pass almost surely from dyadic
endpoints to every integer D, all partial block weights are bounded
by U_k; U_k ->0 a.s. since E U_k<=V(2^k)->0 and
sum_k E|U_k-E U_k|<infinity. Their expectations are also <=E U_k.
The L2 bound on the incomplete block plus the remaining full blocks
gives the stated uniform tail rate.

## Nondegeneracy

The a=1 term is deterministic. For a>=2, conditioning on X_2 leaves
probability 2V(a) for the allowed parity and zero for the other.
The difference of conditional expectations of Z_D is

    2 sum_{a=2}^D (-1)^a V(a)/a.

Since V(a)/a decreases strictly to zero, this alternating series has
limit >=2(V(2)/2-V(3)/3)=2(1/4-1/9)=5/18.
L2 convergence passes to conditional expectations. Total variance
then gives Var Z>= (5/18)^2/4=25/1296.

## Transfer to integers

The finite prefix through D depends only on n mod P(D), provided n>D.
The discrepancy of residue frequencies from uniform, in total
variation, is <=P(D)/N, with <=D/N additional error from n<=D.
For D(N)<N and P(D(N))=o(N), the latter error tends to zero
(as D<=P(D) for D>=2, or directly by Bertrand's postulate).
Alternatively impose D(N)=o(N) explicitly. Apply the finite-prefix
law and the L2 limit. Example: D(N)=floor(sqrt(log N)), since
P(D)<=D! and log(D!)=o(log N). No full-scale transfer asserted.

## Falsifiers / first Lean landing

Do not generalize the variance lemma to arbitrary offset sets:
Q=2 and offsets {0,2} give T=0 or 2 with equal probability,
Var T=1 > L delta(1-delta)=1/2.
Other boundaries: Q=1, L=0, full periods, repeated periods,
p=2, P without 2, and cutoffs at prime endpoints.
The first nontrivial finite theorem to formalize is the exact interval
variance inequality above in rational arithmetic (no probability
library needed), preceded by the row divisibility bound. Suggested
module CenteredRoughMoments.lean, using the existing SieveCounts.lean.
The next theorem is the Abel-weighted interval L2 inequality.
Analytic/probabilistic passage must be proved, not introduced as an axiom.
Exact Lean build, #print axioms, Comparator, CI and independent review
are all outstanding for this new note.

## Prior art and limitations

- Chojecki, #460, forced rough offsets (https://www.ulam.ai/research/erdos-460-v2.pdf).
- Eric Li, arXiv:2606.17955, stronger full-scale normal order and the
  distinct full-scale variance problem (https://arxiv.org/abs/2606.17955).
- Existing Svyable branch proof/unequal-cutoff-correlation-dec07,
  research/RoughPrefixDivergence.md: normalized convergence in probability,
  almost-sure divergence, weighted row bounds. Do not claim these again.
- Finite reduced-residue variance bound also appears in the recent note
  "Erdos problems 385 and 430: the size of F(n)-n for almost all n",
  aiXiv:2612.00667, Lemmas 2-3 (https://aixiv.online/pdf/2612.00667).
- Banks, Ford and Tao, random residue-class sieve, arXiv:1908.08613.
- The distinct candidate is the dyadic moving-cutoff summability,
  centered L2 limit, quantitative tail and parity contrast. Complete
  literature and all-branch duplicate checks remain outstanding.
  No copied source code, no external license asserted for any source.
  No priority, main-conjecture, or Palomar claim.
