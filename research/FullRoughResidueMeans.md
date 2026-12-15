# The full rough sum: mean constant and fixed-residue fluctuation

**Written result, using standard sieve and prime-number inputs.** The full, untruncated self-rough and relaxed sums of [Li v2](https://arxiv.org/html/2606.17955v2#S3) have an exact dyadic mean constant and nontrivial limiting variation between arithmetic progressions. This identifies the profinite projection of any subsequential fluctuation law, not the entire law. It does not resolve the Erdős pointwise conjecture.

Let S be either full sum over d<n with cutoff t_d=d (start at d=1) or t_d=d/(2 log d) (start at d=16). Put c₀=e^(−γ), V_d=Π_(p≤t_d)(1−1/p), and write E_(N;Q,a) for uniform expectation on N<n≤2N with n≡a mod Q, for fixed Q≥1. Let V_d(Q,a) be the exact Haar conditional probability of the avoidance event given n≡a mod Q: primes dividing Q give a deterministic 0 or 1, and all other sieving primes contribute their usual independent factors. The assertions are

    E_(N;Q,a) S(n) = c₀ log log N + C_S + B_S(Q,a) + o_(Q,a)(1),

    C_S = lim_(D→∞) [Σ_(d≤D) V_d/d − c₀ log log D]
                + ∫₁^∞ [ω(u)−c₀] du/u,
    B_S(Q,a) = Σ_d [V_d(Q,a)−V_d]/d.

All sums start at the prescribed starting offset. The first limit exists by quantitative Mertens (and the summable O(log log d/log²d) correction for the relaxed cutoff). The integral converges by the usual convergence estimate for Buchstab's function ω, as in Li (2.3)–(2.4). Once t_d contains all prime divisors of Q,

    V_d(Q,a) = V_d · w_Q(a−d),   w_Q(x)=Q/φ(Q) · 1_{gcd(x,Q)=1}.

The centered multiplier is periodic of mean zero, so the series defining B_S converges by partial summation against the positive decreasing sequence V_d/d; its tail after D is O_Q(1/D). No absolute convergence of this signed series is asserted.

## 1. Small offsets retain the exact conditioning

Fix sufficiently small constant δ>0 and take d≤N^δ. On the progression a mod Q, the avoidance events at primes dividing Q are deterministic. When not already excluded by those primes, use the one-dimensional case of Li's sequence-level beta sieve on its integer parameter k with n=a+Qk; the local masses at other primes are 1/p by invertibility of Q. Count each residue modulo squarefree l with error ≤1, uniformly in the left endpoint. With level comparable to √N (depending on fixed Q), the resulting normalized error for each d is at most

    O_Q(e^(−c log N/log t_d) V_d(Q,a) + N^(−1/2+o(1))).

Finitely many cutoffs below two are exact. Sum by the square-log shells from [the variance proof](FullVarianceLogShells.md), not by a single worst relative error across all offsets. In each shell the summed mass V_d(Q,a)/d is O_Q(1) because V_d(Q,a)≤(Q/φ(Q))V_d. The successive sieve parameters grow at least geometrically, and the weighted absolute errors total o(1). Hence the contribution through N^δ is

    c₀ log log N + c₀ log δ + C_{S,CRT} + B_S(Q,a)
                       + O_Q(e^(−c'/δ)) + o_(Q,δ)(1),

where C_{S,CRT} is the bracketed limit in the theorem.

## 2. In the middle range, the residue bias washes out

Fix δ<β<1 and let N^δ<d≤N^β. We need equidistribution of y-rough integers in a **fixed** modulus Q for x comparable to N and N^(δ/2)≤y≤N^β. This follows directly from the ordinary prime number theorem in fixed progressions. For integers >1 write each y-rough integer uniquely as r p, with p its largest prime factor. The residual r is y-rough, may be 1, and has at most O_δ(1) prime factors counting multiplicity; impose p>y, p≥P⁺(r) and p≤x/r. Since y exceeds all prime divisors of Q, r is invertible mod Q. For each r compare the prime count in a given reduced residue with its 1/φ(Q) share. The error is o_(Q,δ)((x/r)/log N) uniformly: both prime endpoints, if present, are at least y and the upper one is x/r≥y, so the uniform vanishing relative error from the fixed-modulus PNT applies; an equality endpoint adds O(1). Also

    Σ_{r occurring} 1/r ≪_δ 1,

since it is bounded by the sum of the first O_δ(1) powers of Σ_(y<p≤x)1/p=O_δ(1), via Mertens. Endpoint errors sum to O(x/y)=o(N/log N). Consequently the conditional rough count in a reduced residue equals its 1/φ(Q) share of the unrestricted count with error o_(Q,δ)(N/log N), and in a nonreduced residue no integer >1 contributes.

Apply this twice at x=N−d and 2N−d with y=t_d. By Li (2.2), the unconditioned count divided by N is ω(log N/log d)/log d+o_(δ,β)(1/log N), uniformly on this middle range: the shifts d/N vanish, t_d has log t_d=log d+O(log log N) in the relaxed case, and ω is uniformly continuous on the resulting compact u-interval. Normalizing the progression first moment therefore gives, after summing over d in this range,

    Σ_(N^δ<d≤N^β) w_Q(a−d) · ω(log N/log d)/(d log d) + o_(Q,δ,β)(1)
    → ∫_δ^β ω(1/t) dt/t.

The periodic multiplier has mean one; this last step is the Riemann sum in each fixed residue class (or partial summation with the bounded discrepancy of the multiplier and Li's bounded-variation estimate for the Buchstab weight). In particular there is no surviving fixed-residue contrast from this range. For d>N^β, the uniform dyadic offset sieve bound in Li's Lemma 2.3 gives a nonnegative total O(log(1/β))+o_β(1) **pointwise**, so also on the progression. Let β↑1 and δ↓0, using c₀ log δ + ∫_δ^1 ω(1/t)dt/t = ∫₁^(1/δ)(ω(u)−c₀)du/u. That proves the formula.

## 3. Consequences

**A visible fluctuation of the full self-rough sum.** For Q=2 the d=1 term cancels. The limiting difference between the odd and even conditional means is

    2 Σ_(d≥2) (−1)^d V_d/d ≥ 2(1/4−1/9)=5/18.

The inequality is the alternating-series lower bound, since V_d/d decreases. By the law of total variance, the dyadic variance of the full self-rough sum has liminf at least (5/18)²/4=25/1296. The exact alternating replay gives the stronger numeric bracket [0.396632, 0.398412] for the limiting contrast, hence liminf variance >0.0393. Thus the bounded variance from the shell proof cannot collapse to zero; there is a concrete fixed-residue signal on scale one.

**The profinite projection of any full-sum limit.** Let F be the Haar-centered L² limit of the finite rough sums from [the truncated fluctuation law](ShortIntervalsAndProperTail.md). Its conditional expectation at Z≡a mod Q equals B_S(Q,a), by L² convergence and the signed series above. Tightness of the full centered sum follows from the variance bound. For any subsequential joint limit (Z,Y) of the integer and S(n)−c₀ log log N on the profinite space times the real line, bounded second moments imply uniform integrability, so the first-moment formula passes to every clopen residue class. Hence E[Y | Z]=C_S+F(Z). This does **not** imply Y=C_S+F(Z); a residual conditional fluctuation could remain. It implies liminf Var(S)≥Var(F).

**An unconditional full limit law for the envelope gap.** The universal Buchstab integral cancels on subtracting the two mean constants. Thus the full nonnegative relaxed-minus-self-rough band (ignoring d<16) has dyadic mean converging to exactly the sum of its Haar one-offset means. Every finite truncation is periodic and converges to its Haar counterpart, so its empirical large-offset tail vanishes in L¹ in the iterated limit, by subtracting the truncated mean and then increasing its cutoff. Stripping or restoring the finite periodic d<16 correction gives the corresponding result for U−L. Uniform higher moments from the log-shell result imply convergence of all fixed moments by uniform integrability.

Replay: `node research/full-rough-parity-check.mjs`. The replay verifies exact finite alternating brackets and periodic CRT masks, not the analytic limits. No Lean certification or external referee claim.
