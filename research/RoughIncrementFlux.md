# Boundary flux and an exact increment-law error
2026-12-12. Written unconditional argument; novelty unestablished. Finite Lean
identities are in RoughIncrement.lean; each updated declaration requires
the current commit's successful build and named axiom audit. The measure,
finite CRT product, and limiting-law theorems below are not yet formalized.

## Definitions and exact boundary
For any integer x define i_a(x)=1 if no prime p<=a divides x-a. This is a
periodic congruence indicator, not the bounded strict indicator. For n>D,
they agree on 1<=a<=D. Put R_D(x)=sum_{a=1}^D i_a(x)/a and
j_D(x)=1/2-sum_{a=2}^D i_a(x)/(a(a+1))
             -sum_{p<=D prime,p|x+1} i_{p-1}(x)/p.
For every D>=1 and every integer x,
    j_D(x)=R_D(x+1)-R_D(x)+i_D(x)/(D+1).               (BF)
Transport a to a+1 while preserving x-a. The term expires precisely when
a+1 is prime and divides x+1. Reciprocals lose 1/(a(a+1)).
The missing last transported term contributes the boundary in (BF).
The D=1 control is j_1=1/2, while R_1(x+1)-R_1(x)=0.

The Lean weighted identity works for every natural n,D and every real
weight function w. It first proves the exact local selection/expiry
identity, sums it, and reindexes. Instantiating w(a)=1/a gives BF in the
physical n>D range. The Lean natural Rough uses truncated subtraction;
do not call that global function periodic for n<=D. Its arbitrary-interval
telescope is a finite identity, and its closed-prefix corollary explicitly
assumes equality of the endpoint prefix values.

## Exact period mean and L1 limit
Let X have independent uniform residues at each prime and
v_D=product_{p<=D}(1-1/p). Finite CRT and cyclic cancellation give
    E j_D(X)=v_D/(D+1)=:m_D.
The finite means are positive: for D=2, mean j_2=1/6.

The j_D decrease pointwise, since both subtraction sums increase.
Because 1/2-j_D>=0 and E(1/2-j_D)=1/2-m_D<=1/2,
monotone convergence produces an integrable limit J_inf, with
E J_inf=0 and
    E |j_D-J_inf|=m_D.                                (L1)
No variance bound or Mertens estimate is used; 0<=v_D<=1 suffices.

The same coupling gives W1(Law(j_D),Law(J_inf))<=m_D.
The difference of means gives the opposite bound under every coupling.
Thus this Wasserstein-1 distance equals m_D exactly.

## Actual strict integer increments
Let F(n)=sum_{1<=a<n}i_a(n)/a and J(n)=F(n+1)-F(n).
The finite full balance gives J(n)=j_{n-1}(n) for n>=2.
The Lean full_increment_eq_drift certifies this equality using the actual
translated unit, not a dropped last term. For n>D, monotonicity yields
j_D(n)>=J(n), including equality at n=D+1.

Averaging the signed error telescopes:
    sum_{n=2}^N (j_D(n)-J(n))
      =sum_{n=2}^N j_D(n)-F(N+1)+F(2).
Since F(N+1)<=H_N=O(log N), periodic averaging yields
    lim_N (1/N) sum_{n=2}^N |j_D(n)-J(n)|=m_D.        (C)
The finitely many n<=D do not affect this limit. Hence empirical
increment laws converge to Law(J_inf) in W1: compare them to the
finite-period law of j_D, use (C) and (L1), then let D grow.
The resulting fixed-D limsup comparison is at most 2m_D.
The all-exponential-moment argument in RoughIncrementLaw.md remains valid.

## Evidence and provenance
- PR174 base:702c7874d857c7f2c292717cc7a612cb2d0c5fba.
  Its old CI certified four local declarations only.
- PR131 at5a3045a40f3fbc313e795a180deb4c0f1d57fcd0 already contains aligned
  finite expiry balance; it is an internal donor, not a new priority.
- PR4 atda083c367fddce566b41003c4ca01aac6f9af585 contains a written centered
  profinite convergence theorem. The present proof does not require it.
- Independent JS/BigInt replay actually executed while host was offline:
  35,565 period states,13 means,13 sharp boundaries,311 interval telescopes,
  3 negative controls. Python equivalent is check_rough_flux.py; CI runs
  normal and optimized modes separately.
- Exact L1/W1 formula, CRT mean and empirical limit remain written.
  No full #460 resolution or external priority/registry claim.
