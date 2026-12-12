# Centered self-rough truncation: a candidate answer to Li Question 4.19

2026-12-12. AI-assisted written proof candidate; independent review, comprehensive priority search and Lean certification pending. No claim on the full untruncated problem or on the pointwise Erdős conjectures. Source: Eric Li, https://arxiv.org/html/2606.17955v1, §4, especially Lemmas 4.4–4.6 and Question 4.19. Li's exact finite divisor expansion is prior art. The one-sided weighted tail estimate, limiting-law argument, and log-scale block transfer also occur in this repository's earlier FullVarianceLogShells.md, ShortIntervalsAndProperTail.md, and RoughCenteredFluctuations.md. They are not claimed here as new mathematics. The current contribution is formal certification of their finite arithmetic mechanism.

## Apex

Let V(a)=prod_{p<=a}(1-1/p), I_a(n)=1 if no prime p<=a divides n-a, and mu_Y=sum_{a<=Y} V(a)/a. Let Y=Y(N) tend to infinity with log Y/log N tending to zero. On uniform integers N<n<=2N, the centered sum sum_{a<=Y} I_a(n)/a-mu_Y converges in distribution (indeed W_2) to the explicit random series
```
Z = L2-limit_{K->infty} sum_{a<=K} (J_a - V(a))/a,
J_a = product_{p<=a} 1[U_p != a mod p],
U_p independent uniform residues mod p.
```
Z is centered, square integrable, and nondegenerate. No prime conjecture is assumed. This applies to Li's chosen beta_N=1/sqrt(log log N) and more generally beta_N->0 with beta_N log N->infty. It does not assert a law for offsets up to n.

## 1. Signed finite CRT mechanism

For a<b, independence across primes gives E J_a=V(a) and
E(J_a J_b)=V(a)V(b) C_a(b-a), with
C_a(h)=prod_{p<=a} [c_p+Delta_p 1[p|h]],
c_p=1-1/(p-1)^2, Delta_p=p/(p-1)^2.
These factors include p=2, where c_2=0. Expand C_a(h)=sum_{d|P(a)} A_d 1[d|h], with P(a)=prod_{p<=a}p, A_d>=0 and sum_d A_d/d=1 (Li's Lemma 4.6). The sign, rather than a two-sided estimate, gives
```
sum_{h=1}^H C_a(h)=sum_d A_d floor(H/d) <= H.
```
Consequently for any nonnegative decreasing sequence g(h),
sum_{h=1}^H g(h)(C_a(h)-1)<=0 by Abel summation (all initial sums are nonpositive). Use g(h)=V(a+h)/(a+h). For every 1<=K<Y,
```
E |sum_{K<a<=Y} (J_a-V(a))/a|^2
 <= sum_{K<a<=Y} V(a)(1-V(a))/a^2 <= 1/K.
```
Indeed the off-diagonal sum grouped by smaller index a is nonpositive. This is an interval-tail estimate; it is not obtained by subtracting two O(1) variance bounds. The exact finite CRT probability is realized over a full period P(Y). The finite-prefix Cauchy criterion in L2 gives Z and ||Z-Z_K||_2<=1/sqrt(K).

Nondegeneracy: conditional on U_2, each a>=2 has conditional expectation 0 or 2V(a), according to parity. For U_2=1 the conditional centered mean is the alternating sum V(2)/2 - V(3)/3 + V(4)/4 - ... . It converges by monotonicity, and lies at least V(2)/2 - V(3)/3=5/36>0. For U_2=0 its negative occurs. Conditional expectation is continuous in L2, so Var(Z)>=(5/36)^2.

## 2. Integer transfer (all subpower cutoffs)

Use Li's unconditional long-interval sieve estimates (Lemmas 4.4–4.5). For any block B=(L,U] intersected with positive integers, U<=Y<N, write S_B=sum_{a in B}(I_a(n)-V(a))/a. With beta_U=log U/log N, each single/pair mean differs from its CRT model by O(exp(-c/beta_U) times its model probability)+O(N^(-1/2) log N), uniformly in offsets and local residue classes. For U>=2, a=1 is deterministic. Inadmissible pairs have exactly zero joint probability.

Expand the square of S_B. If U<=L^2 and L>=2, Mertens' bound V(a)<<1/log(2a) gives m_B=sum_{a in B}V(a)/a<<1. The sum of weighted off-diagonal model joint probabilities is <= m_B^2/2 by the signed row argument above. Diagonals and centering errors are bounded by O(1+m_B^2). Summing the additive errors costs at most O(N^(-1/2) log N (1+log Y)^2). Thus, uniformly for such blocks,
```
E_N |S_B|^2 <= 1/L + O(exp(-c log N/log U))
                      + O(N^(-1/2) log N (1+log Y)^2).
```
Integer endpoints can be real; replacing L by floor L changes only absolute constants in 1/L. For K>=2, partition (K,Y] using descending endpoints U_j=exp((log Y)/2^j), stopping at K (last lower endpoint K). Each block satisfies U<=L^2; O(1+log log N) blocks. Apply Minkowski in L2, not a bound on all pairs across blocks. The model square-root costs sum to O(K^(-1/2)): after the last block, lower endpoints grow by squaring, starting at a value >=K. Sieve relative square-root errors sum to O(exp(-c' log N/log Y)), since the exponents grow geometrically. Additive square-root errors times the block count are o(1). Therefore
```
|| sum_{K<a<=Y}(I_a(n)-V(a))/a ||_{L2(N<n<=2N)}
 <= C/sqrt(K) + O(exp(-c' log N/log Y)) + o(1).
```
All error constants are independent of the block; this uses the uniformity proved in Li's sieve lemma. For fixed K, the integer prefix is periodic modulo P(K), hence its law converges to that of Z_K in total variation. Its support is bounded and finite, so this also gives W_2 convergence. Compare the full sum and the fixed prefix in W_2 using the displayed L2 coupling bound. Let N tend to infinity and then K tend to infinity. The bound proves the apex. In fact the empirical second moment tends to E Z^2 by the same L2 comparison.

## 3. First formal statements / falsifiers

Suggested module CenteredRoughLaw/FiniteCovariance.lean. State exact finite rational inequalities first, not a statement with a hidden sieve axiom:
- finite_product_prefix_le: for a,H naturals, sum_{h=1}^H C_a(h) <= H.
- decreasing_weight_covariance_row: for nonnegative antitone g, sum_{h=1}^H g(h)(C_a(h)-1)<=0.
- crt_centered_tail_second_moment: for K>=1,Y>=K, uniform r mod P(Y), tail second moment <= sum_{K<a<=Y} V(a)(1-V(a))/a^2.
- nondegenerate_parity: limit variance >=25/1296.
- empirical_block_transfer: prove the uniform sieve estimate or use a pinned independently verified proof of that unconditional estimate. No custom axiom for sieve.

Falsifiers: p=2 and h odd give factor 0, even give 2; H=1 and nonmultiples of the primorial; K=Y empty tail; K=1,Y=2 exact variance 1/16; weights supported only at offsets 2 and 4 give positive covariance, so an arbitrary nonmonotone-weight version is false. Do not assert pairwise negative covariance.

Local exact-arithmetic tests run in the authoring session: 18,000 prefix inequalities (2<=a<=19, 1<=H<=1000); all tails K=0,...,Y-1 for Y=2,3,5,7,11,13, averaging over the whole primorial period (up to 30,030). All passed. No Lean executable was available in that environment. The following script reproduces the tests:
```python
from fractions import Fraction as F
from math import prod
P=[2,3,5,7,11,13,17,19]
for a in range(2,20):
    s=F(0)
    for h in range(1,1001):
        s+=prod(F(p,p-1) if h%p==0 else 1-F(1,(p-1)**2)
                for p in P if p<=a)
        assert s<=h
for Y in [2,3,5,7,11,13]:
    q=prod(p for p in P if p<=Y)
    rho={a:prod(1-F(1,p) for p in P if p<=a) for a in range(1,Y+1)}
    for K in range(Y):
        d=F(0)
        diag=sum(rho[a]*(1-rho[a])/a**2 for a in range(K+1,Y+1))
        for n in range(q):
            z=sum((F(int(all((n-a)%p for p in P if p<=a)))-rho[a])/a
                  for a in range(K+1,Y+1))
            d+=z*z
        assert d/q<=diag
```

## 4. Scope and gates

This is a written unconditional candidate using a published unconditional sieve theorem, not a Lean theorem. Formalize CRT, weighted sums, L2 completion, the uniform one/two-residue sieve estimate and the block transfer. Verify exact-head CI and axioms before any submission. Audit Li's paper and later arXiv/Hexagon/Palomar work for an identical limiting-law claim; if found, reclassify as donor. The existing proper-only law note is separate. The finite declarations now live in `research/centered-rough-law/`; their verification status is determined by the named-declaration axiom audit and CI at the exact commit, not by this written argument. No registry submission has been made.

## Audit details for the sieve remainder

For the one/two-residue counting error, use `2^omega(q) <= tau(q)` and `sum_{q<=sqrt(N)} tau(q) <= sqrt(N)(1+log sqrt(N))`. After normalization by N this gives the explicit `O(N^(-1/2) log N)` used above. The constants and translated-interval uniformity must remain those of the underlying unconditional sieve theorem; the finite Lean package does not supply that analytic theorem.
