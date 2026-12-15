# Prime-only tail as a deterministic half (the “prime-window transfer”)

Written proof for Erdős #460, not a Lean verification or novelty claim. Let n be uniform on N<n≤2N. For t_d=d or t_d=d/(2 log d), put
S_t(n;D)=Σ_(D<d<n) d⁻¹ 1{P⁻(n−d)>t_d}, with P⁻(1)=∞. Then

    S_t(n; sqrt(2N)) → 1/2 in dyadic L².

Thus the top half of the logarithmic offset scale contributes a constant, not residual noise. The same limit holds on each fixed nonempty congruence class (with its conditional average). This does not resolve the remaining mixed prime/composite range, or pointwise divergence.

## 1. Relative windows → fixed windows

Write h=floor(N^(1/3)). [Zaccagnini, Theorem 3.1](https://people.dmi.unipr.it/alessandro.zaccagnini/psfiles/papers/Q429.pdf#page=4) gives, on every dyadic real block [X,2X] with X comparable to N, the normalized L² error o(θ X/log X) for π(x)−π((1−θ)x) about θx/log x, uniformly when θ is comparable to h/N. In its notation one may take ε(X)=0, since θ≫X^(−5/6). Here π counts primes only, not prime powers.

Fix η>0; divide [X,2X] into O_η(1) intervals [u,v] with v/u≤1+η. On each interval bracket the fixed length h between (h/v)x and (h/u)x, and use monotonicity of the prime count in window length. Both corresponding main terms differ from h/log x by O(η h/log N). The triangle inequality and the relative-window theorem give normalized L² error O(η h/log N)+o_η(h/log N), first taking N→∞. Now let η→0. Replacing h/log x by h/log N costs O(h/log² N) over the entire range. Since h is integral, π(x)−π(x−h) is constant on each [m,m+1), so the same estimate holds for integer averages over [N/2,2N] (use two dyadic blocks, including an endpoint if needed). In particular, for all integer shifts a=o(N) with the shifted interval inside this range, the normalized L² error in π(n−a)−π(n−a−h) is o(h/log N), with the **same** bound: its sum of squared errors is bounded by the whole-range sum, and its normalization is N.

## 2. Fixed windows → a weighted prime band

Fix 1/2<β<1 and take D=sqrt(2N) or D=4 sqrt(2N) log(2N). Tile (D,N^β] by disjoint blocks of h consecutive integer offsets, apart from a remainder of at most h; the remainder costs O(h/D)=o(1) pointwise. If a block starts after integer offset b, its prime count is π(n−b−1)−π(n−b−h−1). Its average model value is h/log N with L² error o(h/log N) uniformly in b. Replace weights 1/d within this block by 1/b at a relative cost O(h/D). For rigor, the prime count weighted by 1/b has global L² norm O((h/log N) Σ_b 1/b)=O(1), using Minkowski and the same fixed-window bound. Consequently all the weight-replacement errors total o(1) in L², and the sum of the modeled count errors is o((h/log N) Σ_b 1/b)=o(1).

Finally (h/log N)Σ_b 1/b equals (Σ_(D<d≤N^β)1/d)/log N+o(1)=β−1/2+o(1). All these primes are ≍N on this band, so they automatically exceed either t_d. For either choice of D specified above, a composite n−d cannot be t_d-rough for d>D in its respective model: the self-rough cutoff is ≥sqrt(2N); for the relaxed cutoff with the larger D, it is >sqrt(2N) since d<n≤2N. The exceptional n−d=1 contributes at most 1/(N−1), and does not affect the limit.

## 3. Clip the top and compare cutoffs

The omitted range d>N^β up to n has pointwise mass O(1−β+1/log N), uniformly for β in [3/4,1). Indeed, cover it by doubling offset blocks (A,2A], apply [Li's Lemma 2.3](https://arxiv.org/html/2606.17955v2) with the common lower cutoff t_A, and sum O(1/log A) over O((1−β)log N+1) blocks. Let N→∞ at fixed β, then β↑1. This proves the limit for the self-rough cutoff at D=sqrt(2N), and the relaxed cutoff at D=4 sqrt(2N) log(2N). To move the relaxed cutoff down to sqrt(2N), the same pointwise bound summed over only O(log log N) doubling blocks is o(1). The fixed-congruence version follows by dividing unconditional squared error by the asymptotic density 1/q for a fixed modulus q.

## Reuse and remaining gap

The **prime-window transfer** turns a uniform mean-square approximation for one window length into a weighted-band limit without pairwise prime correlations: fix the relative/absolute window mismatch by monotone bracketing, then sum shifted errors by Minkowski. The hypotheses that matter are a window length o(D), weights nearly flat inside one window, uniform control under shifts on a common range, and negligible clipped tails. A synthetic example that lacks the common-shift control would not justify the Minkowski step.

For #460 this isolates the d≤sqrt(2N) residual. Combining it with the [truncated Haar limit](ShortIntervalsAndProperTail.md) reduces an untruncated fluctuation law to the remaining middle range between the subpower cutoff and sqrt(2N), after its mean is accounted for. The proof does not furnish a two-dimensional finite-parameter Buchstab theorem in that range. No external priority or complete solution is claimed.
