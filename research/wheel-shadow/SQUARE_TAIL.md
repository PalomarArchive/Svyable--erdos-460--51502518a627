# Square completions: a cheap masked prefix does not bound the full sum

**Result class: FALSIFIER.** The finite construction and actual-history forcing are formalized in SquareTailCompletion.lean; the original family's certificate obstruction is formalized in LockedGateObstruction.lean. The reciprocal, height, and diagonal consequences below are **written mathematics**, not new Lean analytic declarations. This result neither proves the all-endpoint divergence in Erdős #460 nor supplies a bounded full-sum subsequence.

## 1. Exact statement

Start with offset zero selected. For each integer n >= 2, scan a=1,...,n-1 in increasing order, selecting a exactly when gcd(n-a,n-b)=1 for every previously selected b, including zero. Write A(n) for this strict anchored history and

\[
S(n)=\sum_{\substack{0<a<n\\a\in A(n)}}\frac1a.
\]

For integers M >= 2, define

\[
Q_M=\prod_{\substack{1\le i\le M\\3\nmid i}} i,
\qquad s_M=2Q_M^2.
\]

For every integer L >= max(M,3), define the actual endpoint

\[
n_{M,L}=2(Q_M+L!)^2.
\]

The finite theorem is:

1. n_{M,L}>L, n_{M,L}=2d^2 for the explicit d=Q_M+L!, and n_{M,L}=2 mod 3.
2. Every prime q <= M other than 3 divides n_{M,L}.
3. For 0<a<=M, a is selected at this endpoint if and only if every prime divisor of a equals 3.
4. Every prime p>s_M with s_M+p<=L gives a selected offset s_M+p at this same endpoint. Moreover M<s_M+p<n_{M,L}.

Consequently, in written real analysis,

\[
\boxed{\quad
\forall M\ge2\ \forall B>0\
\exists L\ge\max(M,3):
\sum_{\substack{M<a<n_{M,L}\\a\in A(n_{M,L})}}\frac1a>B,
\quad}
\]

while the selected positive prefix through M has weight below 3/2.

The quantifiers hold at the same n in the prefix and tail. The tail lower bound uses the original denominators 1/(s_M+p). It is not a density statement, an average, a merely feasible prime ledger, or a change of offset convention.

## 2. Finite proof, following the scan order

Set Q=Q_M, F=L!, s=2Q^2, and n=2(Q+F)^2. Then

\[
n-s=2F(2Q+F).
\]

Every prime q<=L divides F, hence divides n-s. This is the large residue mask that will force the tail. Because 3 does not divide Q and 3 divides F, n is 2 modulo 3. Every prime q<=M other than 3 divides both Q and F and hence divides n. This preserves the small residue mask from WheelShadow.lean.

For a positive a<=M with a prime divisor q different from 3, the anchor rejects a: q divides n and a and therefore n-a. Conversely the mask-prefix theorem proves that a with only prime divisor 3 is selected. Unique factorization identifies these positive integers as the powers of 3, including 1. The factor characterization is Lean-certified; this last elementary identification and its geometric reciprocal sum are written here.

Now take a prime p>s and a=s+p<=L. Suppose some earlier selected c<a blocks a. Let q be a prime common to n-a and n-c. It divides the positive difference a-c, so q<=a<=L. Therefore q divides n-s. Subtracting n-a=n-s-p yields q|p; primality forces q=p.

The remaining difference satisfies

\[
0<a-c=s+p-c<2p.
\]

Its only possible positive multiple of p is p, so c=s. But s is rejected: n and n-s are both even, so the anchor already blocks s. We have contradicted c being selected. Thus a is selected by the actual greedy rule.

This is the precise chronological constraint. A fake blocker assignment cannot assign p to an earlier selected c here: the only possible c is a rejected offset.

### Formal interface

The principal declarations are in namespace Erdos460.Acquisition.SquareTail.

~~~lean
theorem prime_tail_forced {n s p : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hp : Prime p) (hsp : s < p)
    (hrange : s+p < n) (hshift : ¬ S s)
    (hw : ∀ q, Prime q → q ≤ s+p → q ∣ n-s) :
    S (s+p)

theorem square_completion_prefix {M L a : Nat}
    (hML : M ≤ L) (hL : 3 ≤ L) (ha : 0 < a) (haM : a ≤ M) :
    selected (endpoint M L) a ↔
      ∀ q, Prime q → q ∣ a → q = 3

theorem square_tail_forced {M L p : Nat}
    (hp : Prime p) (hsp : base M < p) (hpL : base M + p ≤ L) :
    M < base M + p ∧ base M + p < endpoint M L ∧
      selected (endpoint M L) (base M + p)
~~~

Here fullProduct L is the recursively defined ordinary factorial, base M=2Q_M^2, and endpoint M L=2(Q_M+L!)^2. The module proves the endpoint's mask and congruences, the strict boundaries, base M>=M, and rejection of the shift. No large-integer existence oracle or analytic assumption occurs in these declarations.

## 3. Written analytic consequence

For fixed M, the shift s=s_M is fixed. The finite theorem gives

\[
\sum_{\substack{M<a<n_{M,L}\\a\in A(n_{M,L})}}\frac1a
\ \ge\
H_M(L):=
\sum_{\substack{s<p\le L-s\\p\ {\rm prime}}}\frac1{s+p}.
\]

Since p>s,

\[
\frac1{s+p}>\frac1{2p}.
\]

The sum of reciprocals of primes diverges, so H_M(L) tends to infinity as L tends to infinity. Removing the finitely many primes at most s has no effect on divergence. No theorem on primes in an arithmetic progression is used.

For completeness, the needed Euler argument is elementary. Every positive integer at most N has all prime factors at most N, whence

\[
\sum_{m\le N}\frac1m
\le \prod_{p\le N}(1-1/p)^{-1}.
\]

If the prime reciprocal sum converged, the logarithm of the product would stay bounded, since -log(1-x)<=2x for 0<=x<=1/2. This would bound the harmonic sums, a contradiction.

The selected prefix through M consists of 1,3,...,3^k for the largest k with 3^k<=M. Therefore

\[
\sum_{\substack{0<a\le M\\a\in A(n_{M,L})}}\frac1a
=\sum_{i=0}^{k}3^{-i}
=\frac32(1-3^{-k-1})<\frac32.
\]

These real-valued conclusions are proved on paper in this note. The core Lean module does not import real analysis or assert them as axioms.

## 4. An explicit growing-mask diagonal

Here is a single computable increasing sequence exhibiting the obstruction. Let n_0=0. For each j>=1 put M_j=j+2 and s_j=2Q_{M_j}^2. Let L_j be the least integer satisfying

\[
L_j\ge\max\{3,M_j,s_j,n_{j-1}+1\}
\]

and

\[
H_{M_j}(L_j)>j.
\]

The finite search uses exact primality and rational arithmetic. The fixed-shift divergence from section 3 proves that every search terminates. Set

\[
n_j=2(Q_{M_j}+L_j!)^2.
\]

The Lean finite boundary n_j>L_j proves n_j>n_{j-1}. At these same endpoints,

\[
\sum_{\substack{0<a\le M_j\\a\in A(n_j)}}\frac1a<\frac32,
\qquad
\sum_{\substack{M_j<a<n_j\\a\in A(n_j)}}\frac1a>j.
\]

Thus a bounded prefix at an arbitrarily large cutoff can coexist with an arbitrarily large full tail even under the prescribed square shape. This sequence is a falsifier of a proposed upper-bound inference. It is not the bounded-subsequence alternative requested in the main problem.

## 5. Height and the original fixed family

The integer height is explicit, rather than an untracked CRT lift. Since Q_M divides M! and L>=M, Q_M<=L!. Thus

\[
2(L!)^2\le n_{M,L}\le8(L!)^2.
\]

Also L!/Q_M is divisible by 3 for L>=max(M,3), so the new square root has the form

\[
Q_M+L!=(3k+1)Q_M,
\qquad k=\frac{L!}{3Q_M}.
\]

The original lockedEndpoint M in WheelShadow.lean instead fixes

\[
n_0(M)=2\bigl((3M+1)Q_M\bigr)^2.
\]

Equality at the same M would require L!=3M Q_M. This construction does not impose that equation. It proves that the mask plus even-square shape cannot imply any uniform upper bound on the full sum. It gives no upper or lower asymptotic result for the particular fixed family n_0(M).

## 6. The natural-shift certificate is impossible on the original family

This further obstruction is **Lean-certified** in LockedGateObstruction.lean. For every M>=2 and every prime p>s_M,

\[
\neg\left(\ \forall q\le s_M+p,\quad
q\text{ prime}\ \Longrightarrow\ q\mid n_0(M)-s_M\ \right).
\]

It explains exactly why the successful completion certificate cannot simply be applied to the original fixed multiplier.

The difference factors as

\[
n_0(M)-s_M=s_M(3M)(3M+2).
\]

For M>=4, the product Q_M contains M or M-1 as a factor, so Q_M>=M-1>=3. Therefore

\[
s_M=2Q_M^2\ge6Q_M\ge6(M-1)\ge3M+2.
\]

All three positive factors of the difference are at most s_M. A prime p>s_M cannot divide any of them and hence cannot divide their product. But the required wheel includes q=p and would force precisely that divisibility.

At M=2 the same factor bound holds directly: s=8, n_0=392, and n_0-s=8*6*8. At M=3, s=8 and n_0-s=792; every proposed wheel includes 5, but 5 does not divide 792.

The boundary M=1 is a genuine exception: s=2, n_0=32, the period is 30, and p=3 gives the selected offset 5. The Lean fixtures also certify that offset 19 is selected at both n_0(2)=392 and n_0(3)=800. Thus the obstruction is absence of this sufficient certificate, not absence of the tail selections themselves.

~~~lean
theorem locked_natural_gate_absent {M p : Nat}
    (hM : 2 ≤ M) (hp : Prime p) (hsp : base M < p) :
    ¬ (∀ q, Prime q → q ≤ base M+p →
      q ∣ lockedEndpoint M-base M)
~~~

## 7. Falsification and exact hypotheses

The smallest even-square endpoint above cutoff M=3 satisfying the mask is n=8. Its actual full history is

\[
0,1,3,5,7,
\qquad
S(8)=1+\frac13+\frac15+\frac17=\frac{176}{105}>\frac32.
\]

The prefix through 3 has weight 4/3. This is the smallest direct falsifier of promoting the prefix's 3/2 bound to that whole masked even-square class. The arbitrary-large-tail theorem is the stronger route obstruction.

The independent replay exhaustively searches smaller genuine endpoints for each missing-hypothesis control, taking L=s+p, the weakest wheel cutoff.

| Removed hypothesis from prime_tail_forced | Smallest (n,s,p,L) | Actual blocker |
|---|---|---|
| The shift is rejected; s=0 allowed | (4,0,2,2) | Anchor 0 |
| The shift is rejected; s>0 required | (7,1,2,3) | Selected offset 1 |
| Strict p>s | (8,2,2,4) | Anchor 0 |
| p is prime | (32,2,4,6) | Anchor 0 |
| The wheel divides n-s | (10,2,3,5) | Anchor 0 |

A separate perturbation changes Q=2 to Q+3=5 at L=40. It preserves the small mask and the prefix {0,1,3}, but it changes the old shift's wheel. The old predicted offset 8+17=25 is rejected with gcd(n,n-25)=25. The replay checks this on the actual integer 2(5+40!)^2.

## 8. Provenance and certification

The positive signed-wheel mechanism is already present in [PR123](https://github.com/Svyable/erdos-460/pull/123), at source commit fb7215c713c04903180c954f734d204551a26174. The full signed-prefix identity is present in [PR162](https://github.com/Svyable/erdos-460/pull/162), at source commit 0216d31275df60ded1f8235a0bb9ec9d2f9aef35. This follow-up makes no priority claim for those mechanisms. It gives a core-only reproof with an explicit rejected-shift hypothesis, then integrates the quadratic completion with PR167's mask. No source from those unmerged branches is imported.

Reproduce the exact-head build and both independent replay modes with:

    bash research/wheel-shadow/check.sh

The toolchain is leanprover/lean4:v4.36.0. The script builds AcquisitionFixedPoint, WheelShadow, SquareTailCompletion, and LockedGateObstruction from source, treats warnings as errors, audits 15 existing plus 25 new named declarations, rejects admissions and custom axioms in the new modules, and allows only propext, Classical.choice, and Quot.sound in the printed dependencies. Exact-head Actions checks the PR head commit rather than its synthetic merge commit.

The new replay uses direct integer gcd histories for five positive/boundary completions, up to a 1,738-digit endpoint, scanning only the declared finite prefix at huge endpoints. It also checks the missing-hypothesis minima, perturbation, complete n=8 history, and the M=1,2,3 boundaries of the original-family gate obstruction. It never labels a huge-prefix computation a full scan. Explicit checks remain active under Python -O.

## 9. Exact wall and next flip

The all-endpoint statement still requires

\[
\forall C>0\ \exists N\ \forall n\ge N:\quad S(n)>C.
\]

The competing construction still requires a single explicit increasing family with one uniform bound on the full sum. Neither follows from the current result.

For the original lockedEndpoint family, the next concrete flip is an actual same-endpoint tail theorem:

\[
\sup_{M\ge2}
\sum_{\substack{M<a<n_0(M)\\a\in A(n_0(M))}}\frac1a<\infty.
\]

Together with the already bounded masked prefix, this would give the bounded-subsequence alternative; the endpoints n_0(M) increase. A divergent tail lower bound for that particular family would only kill that construction route and would still not establish all-endpoint divergence.

The present theorem rules out proving this desired upper bound using only the small mask and the equation n=2d^2. Any successful proof must use further arithmetic of the actual multiplier 3M+1 and the chronological history after M.
