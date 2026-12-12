# Growing-residue-fiber variance for Erdős 460

Status: CORE LEAN THEOREMS COMPILED; conditional CRT variance and asymptotic statements remain written proof candidates. AI-assisted. Novelty/priority is not established. The statements below do not resolve pointwise Erdős 460.

## Certified first theorem: exact strided defects

The implementation is [StridedCovariance.lean](growing-residue-fibers/StridedCovariance.lean), using only Lean core 4.36.0. For a positive modulus d and any natural stride q, put e=d/gcd(d,q). Then

    d divides q*h iff e divides h
    hitCount(d,q,H) = floor(H/e)
    e*hitCount(d,q,H) + (H mod e) = H.

For any finite list of positive moduli d and integer coefficients c_d,

    sum_{h=1}^H sum_d c_d (e_d*1[d divides q*h] - 1)
      = -sum_d c_d (H mod e_d).

Consequently every prefix is nonpositive when all coefficients are nonnegative. A separately proved finite Abel lemma preserves that sign after multiplication by nonnegative decreasing integer weights. Rational weights require clearing the finitely many denominators; that application is not asserted as a separate Lean theorem here.

This is the arithmetic cancellation used in the variance proof below. Its geometric content is simply counting marked positions on a strided line: the common divisor shortens the recurrence period, and the unfilled final period is an exact negative remainder. No independence, squarefree modulus, primality or positive-stride assumption is needed. The integer-weight result is not the full CRT covariance theorem.

### Verification and controls

Twelve named declarations are audited. The substantive proof compiled with Lean 4.36.0, warnings fatal, exit 0, and only standard axioms. The CI workflow checks the exact pull-request head, prints the toolchain, reruns all twelve audits, and rejects nonstandard axioms or proof escape hatches. CI evidence is attached to the corresponding commit, rather than inferred from an earlier green build.

The independent checker uses literal integer enumeration: 1,728 count/defect cases, 288 weighted cases, and 16 positive, boundary, falsifier, perturbation and null controls. Both ordinary Python and optimized Python completed successfully; checks use explicit exceptions. The original 668-case rational CRT checker is retained and rerun separately.

Falsifier: d=q=2,H=1 gives naive uncorrected defect +1, while the gcd-corrected defect is 0. Deleting coefficient nonnegativity or weight monotonicity also produces explicit counterexamples.

## Exact wall

The certified bridge crosses divisor counting and finite Abel summation. The conditional CRT model, the covariance expansion with unequal cutoffs, conversion from finite rational weights, the variance inequality and analytic transfer remain outside the present Lean declarations. A clone may inherit this proof plan, not proof status.

Internal duplicate check: [PR133](https://github.com/Svyable/erdos-460/pull/133), head acc706e2050f88c26b12b5265b530d3878dbb05f, already contains a written growing-CRT-cohort theorem on a stronger log-log scale. Do not treat the weaker asymptotic below as a new resolution or a priority claim. Retain this module as an independently checked arithmetic bridge.

## Written finite variance specification

P(a) is the product of primes <= a; delta(a) = product_{p<=a}(1-1/p).
For positive integers q,B,A with q < B <= A and B>=3, let M=lcm(q,P(A)). For each residue r mod q take n uniformly on the fiber n=r mod q of Z/MZ. Define

    X(n) = sum_{B<=a<=A} 1[gcd(n-a,P(a))=1]/a.

Interpret subtraction in Z, or modulo P(a). Then
    |E[X]-sum_{B<=a<=A} delta(a)/a| <= q/B
    Var(X) <= q * sum_{B<=a<=A} 1/a^2 <= q/(B-1).

Both statements hold for every fiber, including nonunit residues and nonsquarefree q. This is a uniform finite conditional bound, not the unconditioned density theorem.

## Proof

All prime factors of q are <= a. Write delta_q=prod_{p|q}(1-1/p), R_a=prod_{p<=a,p not dividing q}p and D_a=delta(a)/delta_q. By CRT the unpinned residues are independently uniform even after conditioning on n=r mod q. The indicator is zero unless gcd(r-a,q)=1; on permitted offsets its mean is D_a.

The mask m_a=1[gcd(r-a,q)=1] is q-periodic with mean delta_q. On any interval its centered prefix sums have absolute value <=q: split into full periods and a remainder. Abel summation with decreasing weights D_a/a gives the mean error at most q D_B/B <= q/B.

For variance, decompose X as a sum X_s over the q residue classes s of a mod q, discarding the forbidden classes. In any allowed class, for a<b with b-a=qh, CRT gives
    Cov(I_a,I_b) = D_b ( C_a(h) - D_a ),
    C_a(h) = product_{p|R_a} (p-2+1[p divides h])/(p-1).
All p|R_a are coprime to q, so p divides b-a iff p divides h. Expanding the nonnegative numerator as a sum over squarefree divisors d|R_a, the number of h in [1,L] divisible by d is floor(L/d)<=L/d. Consequently
    sum_{h=1}^L C_a(h) <= L product_{p|R_a} ((p-2+1/p)/(p-1)) = L D_a.
The last equality uses (p-2+1/p)/(p-1)=(p-1)/p. Thus every prefix of C_a(h)-D_a has nonpositive sum. In the fixed class the future offsets form a consecutive list of h, and D_b/b is nonincreasing; Abel summation makes the entire weighted upper covariance row nonpositive. The variance of X_s is therefore at most sum_{B<=a<=A,a=s mod q} a^-2, including the diagonal. Pointwise Cauchy-Schwarz on the q centered X_s and expectation gives Var(X)<=q sum_s Var(X_s)<=q sum_{a=B}^A a^-2. Integral comparison gives q/(B-1).

## Quantitative consequence (paper only)

Fix 0<beta<1 and epsilon>0. Let L=log log log N, A=floor(sqrt(log N)), B=max(3,q+1). Uniformly over 1<=q<=exp((log log N)^beta) and r mod q, among integers n in (N/2,N] with n=r mod q the fraction satisfying

    S(n) < ((1-beta)*exp(-gamma)-epsilon)*L

is O_{beta,epsilon}(L^-2). Here S is the anchored positive-offset greedy reciprocal sum with strict a<n; the same lower bound holds for the forced sum F(n)=sum_{1<=a<n}1[P^-(n-a)>a]/a (P^-(1)=infinity).

Proof: eventually B<=A<n. If an offset a is rough, any common prime of n-a and any earlier n-b (0<=b<a) would divide a-b<=a, a contradiction; hence X<=F<=S. Mertens' product theorem gives delta(a)=(exp(-gamma)/log a)(1+O(1/log a)); sum and integral comparison give sum_{B<=a<=A}delta(a)/a=exp(-gamma)(log log A-log log B)+O(1), uniformly in B. Since log log A=L+O(1) and log log B<=beta*L+O(1), E[X]>= (1-beta)*exp(-gamma)*L-O(1). The variance bound is <=1 for B>=q+1. Chebyshev gives the claimed exceptional fraction over the full CRT fiber for sufficiently large N. The progression n=r mod q visits this fiber periodically with period P(A)/gcd(P(A),q) in its progression index. The incomplete-cycle discrepancy in relative frequency is O(q P(A)/N)=N^{-1+o(1)}, uniformly: P(A)<=A^A and q=N^{o(1)}. This proves the stated estimate without asserting pointwise divergence or the full log log N scale.

## Prior art and falsifiers

- Chojecki forced rough lower bound: https://www.erdosproblems.com/460
- Li arXiv:2606.17955, average and normal-order work; full paper comparison of growing-modulus variants still required.
- Svyable/erdos-460 PR #29 (head 1f95c28c4c220acac04145057f8497ddf864721a) has the unconditioned prefix-sign proof. PR #4 already has the unconditioned log log log N scale. Reuse, do not claim either as novel. The candidate contribution here is uniformity across growing fibers with explicit q/(B-1) and q/B bounds.
- Dropping q<B can invalidate the mean identity: q=3, r=0, A=B=2. Actual mean=1/4; the incorrectly factored mean=3/8, because 3 is not in P(2).
- Pointwise replacement of the density claim is unjustified: a primorial endpoint forces the rough prefix sum through A to equal 1 (for n=P(A)>A). This does not bound the whole greedy tail.
- Kill novelty if an equal/stronger conditional fiber statement already exists; retain as bridge only. Kill mathematical claim on an exact finite counterexample.

## Remaining Lean landing

Land the conditional CRT theorem in the repository's pinned Lean/mathlib 4.36.0 project only after the fiber definition and the coprime-stride hypotheses are certified. The core module above deliberately has no mathlib dependency. Next declaration: finite conditional variance at most q times the sum of reciprocal squares. Then certify the conditional mean error. Mertens and period-to-interval transfer form a later analytic stage. No theorem stubs or custom axioms stand in for those steps.
