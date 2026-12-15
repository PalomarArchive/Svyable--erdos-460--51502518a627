# Short intervals and a double-exponential proper-only tail

**Written extension of the log-shell argument.** This concerns both greedy conventions of Erdős #460, the extremal weight M, and the proper-only limiting law. It does not settle the pointwise conjecture.

Write L and U for the self-rough and relaxed envelopes in [Eric Li, equations (1.5)–(1.7)](https://arxiv.org/html/2606.17955v2#S1), W_b for either greedy total, and P_b=W_b−L for its proper-only part. The bounds L≤W_b≤M≤C+U hold by Li's certificate and the forced self-rough inclusion. Write c₀=e^(−γ).

## 1. Local normal order below the power scale

For integers X≥H with H sufficiently large, let I=(X,X+H] and put

    Δ(X,H)=log(log(2X)/log H) ≥ 0.

For all 2≤p≤√log H and either S=L,U, one has

    ||S−c₀ log log X||_(L^p(I)) ≪ 1 + log(p+2) + Δ(X,H).

The same bound holds for S=W_b,M; and ||P_b||_(L^p(I)) obeys it without a center.

Proof: in the [full-variance proof](FullVarianceLogShells.md), truncate at H^δ for the same fixed small absolute δ and use log-shell endpoints B_j=H^(δ/2^j). In I every supported CRT residue modulo q differs in count from H/q by at most one, independently of X. Thus exactly the same one- and two-point beta-sieve estimate holds with level floor(√H) and normalized additive error O(H^(−1/2)log H). Incompatible parity pairs still have zero count and zero local mass. The signed covariance bound is a complete-residue identity independent of I. The deterministic pointwise shell bound and the sum of p-th roots in the original proof are unchanged. Every retained offset is less than n throughout I, since H^δ<X. The truncated center is c₀ log log H+O(1).

The high tail H^δ<d<n is bounded pointwise by summing the crude interval sieve on dyadic offset blocks. Its weight is

    O(Σ_(D doubling, H^δ/2 ≤D≤2X) 1/log D)
      = O(1 + log(log(2X)/log H)).

This uses Li's Lemma 2.3 with the common weaker threshold t_D on each full block (or fewer offsets after intersecting d<n); in either model log t_D is comparable to log D. The change of center from log log H to log log X is bounded by Δ. The pointwise sandwich transfers the result to M,W_b, and P_b≤C+U−L transfers it to the proper-only sum.

For example, take H≥exp(log X/(log log X)^A) with A fixed (and H≤X). Then Δ=O_A(log log log X), so every such interval has the same relative normal order for M and both W_b. More quantitatively, for each fixed η>0, choose κ>0 sufficiently small and p=floor((log H)^κ) so that the L^p bound is at most (η/2) log log X for all sufficiently large X. The number of deviations exceeding η log log X on **each** such interval is then at most H exp(−c(log H)^κ). This is subpower interval length, not a pointwise bound.

## 2. Proper-only limiting law and all its moments

For I=(X,2X] the gap Δ is bounded. For each fixed p, the preceding inequality implies a uniform asymptotic p-th moment bound for P_b on all dyadic blocks. Partition any prefix into dyadic-sized consecutive blocks (using integer endpoints; an omitted finite initial segment is negligible for fixed p); hence

    limsup_(N→∞) [N⁻¹Σ_(n≤N) P_b(n)^p]^(1/p) ≤ C log(p+2)   (p≥2).

Use the existing [proper-only weak limit](ProperLimitingLaw.md), denoted μ_b. Bounded truncations of x^p transfer the moment bound to μ_b. Moreover the uniform bound at p+1 controls the p-th moment tails by 1/T for P_b>T, so all positive real moments converge, not just the first moment previously tracked (orders less than two use the second moment). Optimizing Markov over p gives absolute c,C>0 such that

    μ_b((t,∞)) ≤ C exp(−exp(c t))    for t≥0.

Indeed for large t take an integer p≈exp(t/(4C₁)), where C₁ is the norm constant; the ratio C₁log(p+2)/t is then ≤1/2. In particular the limiting law has finite exponential moments of every finite positive order. This is not a uniform bound on every finite empirical exponential moment.

## 3. Independent direct proof of the limiting tail

There is a separate route to the last tail bound that does not need the interval beta sieve in §1. In the Haar model of the proper-only limiting law, a selected proper offset d has a least divisor prime p≤d; different selected offsets cannot reuse p. If d≥16 and p≤d/(2 log d), charge its weight to 1/(p log p), as in Li's bounded-cost certificate, and sum over distinct p to get an absolute cost. The other proper offsets are among those counted by

    B = Σ_(d≥16) (1/d) 1_{ d/(2 log d) < P⁻(X_Haar−d) ≤ d }.

Thus V_b, the Haar proper sum, is at most C+B, including the finite small offsets. These statements are valid on every finite periodic truncation and then in the nonnegative limit. For Haar residues, primality of each candidate divisor and the least-prime interval event are just finite congruence conditions; by CRT its probability is exactly V(d/(2 log d))−V(d), where V(y)=Π_(p≤y)(1−1/p). Quantitative Mertens bounds this by O((1+log log d)/log² d), by comparing 1/log(d/(2 log d)) with 1/log d and including the errors O(1/log² d). Consequently E B is finite. Use shells (A_j,A_j²] with A_j=2^(2^j), and write B_j=U_j−L_j for the relaxed-minus-self-rough shell difference (the finitely many offsets below 16 may be omitted). Each shell is uniformly O(1) pointwise: apply the uniform interval upper bound to dyadic offset blocks inside the shell, imposing their weakest relaxed cutoff. For Haar X use an integer representative modulo the finite product of sieving primes for that block. The mean E B_j is nonnegative, and the sum of these means is finite by the displayed density bound.

Now apply the signed CRT covariance argument from §1 of [the variance proof](FullVarianceLogShells.md) **separately** to the self-rough and relaxed sums. A Haar residue is uniform over each finite period, so their centered L² norms are both O(A_j^(−1/2)); no finite-interval beta sieve or error term is needed. The centered B_j therefore has the same L² bound by the triangle inequality, and interpolating with its absolute pointwise bound gives

    ||B_j−E B_j||_p ≪ A_j^(−1/p),   p≥2.

These bounds sum to O(log(p+2)), by splitting at 2^j≈p. The means sum to O(1); Minkowski on finite sums and monotone convergence for the nonnegative B_j give ||B||_p≪log(p+2). This supplies the double-exponential tail directly from the Haar construction. Using only the expectation of the high tail would give a single exponential, not the double-exponential conclusion.

For scale, the existing factorial forcing lower bound, with M=(y+3)! and weight at least log log y−O(1) by the prime reciprocal sum, yields μ_b((t,∞))≥exp[−exp(exp(t+O(1)))]. This lower bound is much smaller than the upper bound, so neither the sharp tail nor pointwise behavior is decided.

## 4. A genuine centered limit law for the truncated full rough sums

Let V_t(d) be the one-point CRT mass for either cutoff. For Haar-uniform Z in the profinite integers, finite centered sums

    F_D(Z)=Σ_(d≤D) [I_d(Z)−V_t(d)]/d

are Cauchy in L². In fact for any D'<∞ with D'>D, the signed weighted rows from §1 of the variance note are nonpositive even on the offset interval (D,D'], so the squared L² difference is ≤Σ_(d>D)1/d²≤1/D. Let F be the limit. This identifies a single distribution at the absolute (unscaled) fluctuation scale.

Take H→∞, X≥H, and a cutoff Y=Y(H)→∞ with log Y/log H→0. Over uniform integers n in (X,X+H], the law of

    Σ_(d≤Y) [I_d(n)−V_t(d)]/d

converges weakly and in second moment to the law of F, uniformly in X≥H. Here “in second moment” means that the numerical second moments converge, not that the variables on different probability spaces are identified. To prove it, fix D. The d≤D part depends on a fixed finite period, so its empirical law and second moment converge uniformly by interval counting. For the remaining offsets, split (D,Y] into the shells with tops Y^(1/2^j), clipping the last shell at D. Apply §1 with sieve level floor(√H), and moment estimate at p=2. The sum of the CRT standard-deviation bounds is O(D^(−1/2)): scanning backward, all uncut lower endpoints are at least D,D²,D⁴,… (a last clipped shell costs at most D^(−1/2)). The sum of square roots of relative sieve errors tends to zero, since the smallest sieve parameter is comparable to log H/log Y→∞, and it doubles forward. Additive errors still tend to zero after summing O(log log H) square roots. Thus the empirical L² norm of the discarded range is bounded by O(D^(−1/2))+o_H(1). For weak convergence compare bounded Lipschitz functions and then let D→∞. For convergence of second moments use the same L² approximation and uniform boundedness of the norms. No empirical limiting law for the **untruncated centered** full sum is claimed: in this argument its large-offset contribution is not negligible at scale one.

## Scope

The uncentered proper-only tail (§3) is separately derived from Li's charging argument, the uniform upper sieve, Mertens, the exact CRT covariance sign, and the known profinite construction. The local and moment-convergence results (§§1–2, 4) depend on the written log-shell proof and its cited classical beta-sieve estimate. No Lean check, external referee, or novelty claim.

The double-exponential bound here is superseded for the limiting law by [the triple-exponential Haar argument](HaarRoughTripleTails.md). The finite-interval and truncated-law conclusions here remain separate.
