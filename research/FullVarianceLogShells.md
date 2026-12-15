# Settling Li's full-variance conjecture (4.3) by logarithmic shells

**Written proof draft — pitch.** The new part is proving Li's open full-variance bound, not the normal order itself. Li's revised preprint already proves normal order e^(−γ) log log n for almost all n (his Theorem 1.4), with exceptional set O(N log log log N / log log N), and leaves the full variance (his (4.3), called there "the natural full variance conjecture") open. This draft settles that conjecture — the full dyadic second-moment bound E_N|S(n) − e^(−γ) log log N|² ≪ 1 — and shrinks the exceptions to N·exp(−c(log N)^κ), using Li's finite CRT factors, his stated sequence-level beta-sieve fundamental lemma (Lemma 4.3), and logarithmic shell decomposition. It also applies to Li's relaxed upper envelope, hence (by the sandwich in §3) to both greedy sums. It is not a pointwise resolution of Erdős #460, not yet Lean-checked end-to-end or externally refereed, and not a priority claim.

**Audit points.** (i) *Cutoff:* truncation at N^δ works — Li's Lemma 2.3 gives each tail block O(1/log D) pointwise, doubling blocks from N^δ to 2N sum to O(log(1/δ)), and log log N^δ shifts the center only by a constant. (ii) *Large offsets:* the period never needs to be smaller than N — each shell is sieved on the actual interval (N,2N] at level √N with cutoff at most N^δ, so the sieve parameter is at least 1/(2δ); Minkowski over shells avoids cross-shell covariances entirely. (iii) *Forced vs greedy:* the draft covers the greedy sums too, not only the forced sum (see §3). The CRT pair factor, mean-one normalization, prefix sign, Abel step, μ²/2 bound, L^p interpolation, and Markov exponent are checked in the derivation below.

**Lean scope (exact).** The Lean file on branch `proof/period-variance-row-sign` (`PeriodVariance.lean`, head `1f95c28`) proves only §1 in period form — the prefix sign and row sign with cutoff d — plus density-one Theorem B. It does not cover the relaxed cutoff d/(2 log d) used for U, or the sieve transfer and tail in §§2–3; those rest on Li's Lemma 4.3 and equation (4.13), taken as stated. So: §1 Lean-checked (period form), §§2–3 written, conditional on Li's stated sieve inputs.

Let I_d(n) indicate that n−d has no prime factor at most t_d. Use either t_d=d for d≥2 (the d=1 term may be restored at bounded cost), or t_d=d/(2 log d) for d≥16. Both cutoffs are increasing and have log t_d comparable to log d. Write V_d=Π_(p≤t_d)(1−1/p), and E_N for expectation over integers N<n≤2N. The claims for both resulting sums S(n)=Σ_(d<n) I_d(n)/d are

    E_N |S(n) − exp(−γ) log log N|² ≪ 1,
    ||S(n) − exp(−γ) log log N||_(L^p(E_N)) ≪ log(p+2)
        uniformly for 2≤p≤√(log N).

## 1. A one-sided CRT covariance estimate

In a complete residue period for offsets a<b the joint probability is V_a V_b C_(t_a)(b−a), as in Li (4.8)–(4.9), with the same formula for increasing split cutoffs. At a prime p≤t_a its factor is

    1 − 1/(p−1)² + [p/(p−1)²]·1_(p | b−a).

In particular the base factor at 2 is zero and the coefficient is two. Expanding over squarefree q composed of the sieving primes gives C_y(h)=Σ_q α_q 1_(q|h) with α_q≥0 and Σ_q α_q/q=1 (each local mean equals one). Thus every unweighted prefix obeys

    Σ_(1≤h≤H) (C_y(h)−1) = Σ_q α_q (floor(H/q)−H/q) ≤ 0.

For offsets in (A,B], fix an a in the shell and sum the covariance with later offsets, weighted by V_(a+h)/(a+h). The row starts at h=1 and this weight is nonnegative and nonincreasing, so Abel summation preserves the nonpositive sign. Offsets outside the initial allowed range are simply not chosen as a; for every chosen a its allowed later b fill the row. Therefore the CRT variance of the shell is bounded above by Σ_(d>A)1/d²≪1/A. If μ=Σ_(A<d≤B) V_d/d, the weighted sum of positive joint probabilities over a<b is at most μ²/2. No estimate of individual positive covariances is used.

## 2. Multiply the sieve error by just one shell's mass

Fix small absolute δ>0. Let B_j=N^(δ/2^j), A_j=√B_j, and take consecutive shells (A_j,B_j] through the last with A_j≥2; the remaining offsets are at most four. Each μ_j=O(1) by Mertens, because B_j=A_j² and V_d≪1/log d (small offsets harmless).

For one or two offsets in shell j, sieve the interval (N,2N] up to the largest cutoff z≤B_j with level floor(√N). For every squarefree q the remainder after replacing each allowed congruence count by its interval-length main term is bounded by 2^ω(q): counting the excluded residue classes modulo q is exactly CRT. The sum through level is O(√N log N), by 2^ω(q)≤τ(q). If both classes modulo 2 are forbidden, the empirical and CRT probabilities are both zero. Otherwise the local g(p) lies in [0,1), has g(p)≤2/p, and the dimension-two product hypothesis is uniform by Mertens, separating p=2 and applying −log(1−g(p))≤2/p+O(1/p²) at p≥3. This is precisely the verification in Li's Lemma 4.4; invoke Lemma 4.3 directly, which only requires that s_sieve≥s₀, not that it tend to infinity.

Choose δ so even j=0 meets that threshold for large N. By Li (4.13), a normalized empirical marginal or pair probability differs from its CRT value by

    O(ρ_j × CRT probability + ε_N),     ρ_j≪exp(−c·2^j/δ),
    ε_N=O(N^(−1/2) log N).

On expanding E_N|S_j−μ_j|², the relative errors contribute O(ρ_j): use the weighted pair bound μ_j²/2 above, the diagonal sum bounded by Σ1/d², and the one-point bound μ_j=O(1). The absolute errors cost at most O(ε_N log²N) after harmonic summation, including the first-moment contribution multiplied by μ_j. Thus

    E_N|S_j−μ_j|² ≪ A_j^(−1) + ρ_j + ε_N log²N.

Minkowski sums the square roots. Reverse the shell order to see that A_j≥2^(2^k) at k shells back from the last, so Σ A_j^(−1/2) is bounded. The sum of ρ_j^(1/2) is bounded by double-exponential decay forward; O(log log N) absolute-error roots tend to zero. This proves normalized bounded variance for the truncated sum without requiring a fixed-power pair asymptotic.

## 3. Add back the tail, and improve the exceptional count

For any offset block (D,2D], Li's crude interval sieve (Lemma 2.3) bounds the pointwise contribution of either cutoff by O(1/log D): impose the weaker t_D-roughness over a full interval of length D and discard offsets at least n. For the truncated tail d>N^δ through d<n≤2N, sum these bounds over doubling D to obtain O_δ(1) pointwise. The same argument within any shell (A,A²] gives O(1) pointwise, including a possible truncated final block. The center Σ_(d≤N^δ) V_d/d=e^(−γ) log log N+O_δ(1) by quantitative Mertens; for the relaxed cutoff the additional reciprocal logarithm error O(log log d/log²d) is summable with weight 1/d. This proves the asserted second moment.

In fact the shell fluctuations Z_j=S_j−μ_j are uniformly bounded. Interpolating with that bound gives ||Z_j||_p≤C^(1−2/p)(E_N|Z_j|²)^(1/p). The sums of forward ρ_j^(1/p) and backward A_j^(−1/p) are each O(log(p+2)), by splitting at 2^j=p in the corresponding order. The ε_N term gives o(1) uniformly up to p≤√log N, even after multiplying by the number of shells. Minkowski and the bounded tail give the claimed L^p estimate.

Li's deterministic sandwich is L≤M≤C₀+U (his Lemma 3.3). Each greedy variant in this repository contains all forced self-rough offsets (including the convention requiring coprimality with n), by the divisibility argument in the repository README, so L≤W by forcing; and W≤M because M is a supremum over such sums. The same moment estimates then follow for U, hence for M and W by the sandwich. Both ends have the same center e^(−γ) log log N and bounded variance, so the greedy sums inherit the normal-order window and the exception bound below. In particular for each fixed η>0, take p=floor((log N)^κ) for sufficiently small κ>0 depending on η and the implicit norm constant. Markov gives at most N exp(−c (log N)^κ) exceptions in (N,2N] to the normal-order window of radius η log log N. The same order of exception bound holds up to N, with adjusted constants, by splitting at √N and dyadically summing: above √N, replacing the block center by e^(−γ) log log n is bounded uniformly and log N for the block is comparable to log N for the full range. No bound on the largest exceptional values for all n is claimed.

**Replay of the discrete sign identity:** `node research/log-shell-prefix-check.mjs`. This checks exact prefix and weighted-row signs over small complete primorial periods. The asymptotic statement depends on the written arguments and the cited standard sieve input, not on a finite computation.

## Follow-up

[Short intervals and the proper-only tail](ShortIntervalsAndProperTail.md) extends the shell bound to translated subpower intervals and sharpens the limiting-law upper tail to double exponential (with a separate direct Haar-model proof). `node research/translated-interval-crt-check.mjs` replays the exact interval-translation input.

[Full rough residue means](FullRoughResidueMeans.md) identifies the exact mean constant and the limiting projection onto fixed congruences, including a nonzero parity contrast and a full envelope-gap law.
