# Strict forced-sum increments: exact prime-expiry balance and empirical law

2026-12-12. Written unconditional proof candidate; independent novelty review pending. Not a resolution of pointwise #460. The observable is Chojecki's forced sum, not the greedy sum. Prior work: https://www.erdosproblems.com/460 ; Eric Li https://arxiv.org/abs/2606.17955 ; own PRs #4, #24, #29 (centered rough fluctuations and variance), #131 (moving-square-root expiry), #151 (adjacent falls/rises of greedy sum). The proposed distinction is the limiting law of actual strict full forced-sum increments, with sharp support and all exponential moments. No copied source.

## Exact theorem

Let I_a(n) = 1 if 1 <= a < n and every prime dividing n-a exceeds a, and 0 otherwise. F(n) = sum_{1<=a<n} I_a(n)/a. For n>=2 define J(n)=F(n+1)-F(n). Then
```
J(n)=1/2 - sum_{2<=a<n} I_a(n)/(a(a+1))
           - sum_{p<=n prime, p | n+1} I_{p-1}(n)/p.
```
Indeed (n+1)-(a+1)=n-a. The threshold increases by one, so an existing term expires only when a+1=p is prime and divides n-a, equivalently n+1. Each transported term loses 1/(a(a+1)), and expired terms lose an additional 1/(a+1). The new offset 1 contributes 1, while the old offset 1 loses 1/2 by transport. This proves the identity and J(n)<=1/2 (equality n=2).

## Limiting law, L1 approximation, sharp support

Let X be a tuple of independent uniform residues modulo all primes (equivalently uniform Haar residues), and define I_a(X) by avoiding the residue a at primes <=a. Define E_p(X)=1_{X=-1 mod p} I_{p-1}(X). Set
```
J_D(X)=1/2-sum_{2<=a<=D} I_a(X)/(a(a+1))
           -sum_{p<=D prime} E_p(X)/p.
```
The two nonnegative subtraction sums converge almost surely: the first is bounded by 1/2, and the expected second is at most sum_p 1/p^2. Write J_infty for their resulting limit. E|J_D-J_infty| <= 1/(D+1)+1/D. For integers n>D the analogous approximation differs from J(n) by nonnegative omitted terms. Averaging over n<=N, its limsup L1 error is at most 1/(D+1)+1/D: the deterministic regular tail telescopes; the prime tail is bounded by sum_{p>D,p<=N} 1/p * (1/p+1/N), since E_p(n)<=1_{p|n+1}; the O(H_N/N) part vanishes. Finitely many n<=D are harmless. For fixed D, J_D(n) is periodic modulo the product of primes <=D, with law tending to the CRT law of J_D(X). Triangle inequality against any bounded Lipschitz test function gives weak convergence of empirical J(n) to J_infty; the same L1 argument gives convergence of means. The empirical mean telescopes to zero because F(N+1)<=H_N=O(log N). Thus E J_infty=0.

For arbitrarily large negative jumps choose the progression n=-1 modulo the primorial through y, with n>y. Every prime p<=y then has I_{p-1}(n)=1, since for q<p the translated integer n-(p-1) is -p modulo q. Thus J(n)<=1/2-sum_{p<=y}1/p. Classical divergence of prime reciprocals yields liminf -infty and unbounded negative support of the Haar limit; each such progression has positive density.

For the other endpoint condition X=0 modulo all primes <=D. Then all I_a(X)=0 for 2<=a<=D, and all E_p(X)=0 for p<=D. For p>D, the conditional expectation of E_p is at most 1/p, by independence of the residue at p. Conditional expected remaining loss is <=1/(D+1)+1/D. Markov gives positive probability that the loss is <epsilon for sufficiently large D. Consequently the upper support endpoint is exactly 1/2. Weak convergence and the pointwise upper bound imply limsup J(n)=1/2, with positive lower density of jumps within epsilon of that endpoint. No conclusion about pointwise divergence F(n) or the full greedy sum.

## Exponential moments (actual endpoints as well as limit)

|J(n)| <= 1/2 + sum_{p|n+1} 1/p. For lambda>0, put b_p=exp(lambda/p)-1. Expanding the product over squarefree divisors and counting multiples in 1..N+1 gives
```
(1/N) sum_{2<=n<=N} exp(lambda |J(n)|)
 <= exp(lambda/2)*(1+1/N)*product_{p<=N+1}(1+b_p/p).
```
The product converges, since b_p=O_lambda(1/p). For each lambda choose 2lambda to obtain uniform integrability; weak convergence therefore gives convergence of exponential moments at lambda (and consequently all absolute polynomial moments). This also proves the limiting law has all positive absolute exponential moments. This argument is independent of an unproved global variance bound for F.

## Certification gates

Written proof, not an independently reviewed novelty claim. Standalone Mathlib candidate RoughIncrement.lean formalizes offset transport, composite stability, expiry iff, endpoint divisibility. Full sum identity and empirical-law arguments above are NOT Lean formalized. Local Lean unavailable. Dedicated CI runs the finite module with warning-as-error and checks the named transitive axioms. No submission, no merge. Exact replay script checks n=2..1200 and boundary n=2,5.
